#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""训练数据制作器 —— 人工标注 hold/B/S 的桌面工具（纯标准库，不联网）

定位：stock_predict 桌面版的裁剪发行——去掉预测/回测/联网/插件/多市场，
只保留「看图 → 人工标注 → 反馈 → 落盘」一条流水线。数据只读自 stock_cache.db。

防作弊口径（这是训练数据，屏幕上不给答案也不给身份）：
  * 标注时只给 行业 + K线 + 指标；不给日期、代码、名称，横轴只有「第k天」。
  * 随机选股 → 该股历史按窗口顺序切分（相邻窗口衔接），逐段标注。
  * 反馈系统：选择后立即在图上展示决策点之后的剩余K线（长度可调，默认=窗口），
    看走错了可以直接改判；确认后才落盘并进入下一段。
  * 保存：确认一题即时追加 session jsonl（防崩溃备份）；
    退出程序时汇总生成 labels/训练数据_*.jsonl（纯训练字段，无日期无代码）
    + labels/溯源_*.jsonl（代码/日期区间，仅人工核对用）。

界面：同款 stock_predict「高对比」主题（纯黑底 + 白字 + 亮黄强调）。

快捷键：H/B/S=选/改判  Enter/空格=确认  N=跳过此段  U=撤销上一条  Ctrl+Q=保存并退出
"""
import configparser
import glob
import json
import os
import random
import sqlite3
import sys
import time
import tkinter as tk
from tkinter import ttk, messagebox

APP_DIR = os.path.dirname(os.path.abspath(__file__))
INI_PATH = os.path.join(APP_DIR, "labeler.ini")
LABELS_DIR = os.path.join(APP_DIR, "labels")
DEFAULT_DB = "/home/lan/桌面/stock_predict/stock_cache.db"

WARMUP = 60          # MA60/BOLL 等指标预热；切片从第 WARMUP 根开始，保证窗口内指标全有效
PICK_TRIES = 300     # 随机选股最大尝试次数
APP_TITLE = "训练数据制作器 v0.2"

# ---- 指标参数（与 stock_predict 缺省口径一致）----
MACD_FAST, MACD_SLOW, MACD_SIGNAL = 12, 26, 9
KDJ_N, KDJ_M1, KDJ_M2 = 9, 3, 3
RSI_N1, RSI_N2 = 6, 12
BOLL_N, BOLL_K = 20, 2.0
ADX_N, ADX_SMOOTH = 14, 14

# ---- 同款「高对比」主题（移植自 stock_predict THEMES["contrast"]）----
UP, DOWN = "#ff2d2d", "#00e676"
BG, GRID_C, GUIDE_C = "#000000", "#3a3a3a", "#6b6b6b"
AXIS_TXT, TITLE_TXT, CROSS_C = "#ffffff", "#ffffff", "#ffff00"
DARK_BG, PANEL_BG, FIELD_BG = "#000000", "#0a0a0a", "#111111"
FG_MAIN = "#ffffff"
BTN_BG, BTN_FG, BTN_BORDER = "#000000", "#ffffff", "#ffffff"
ACCENT = "#ffee00"
MA_COLORS = {5: "#ffb000", 10: "#00d4ff", 20: "#ff7ae0", 60: "#ffee00"}
BOLL_MID, BOLL_BAND = "#e8c14a", "#8fa0ad"
C_K, C_D, C_J = "#ffb000", "#00b7ff", "#ff7ae0"
C_PDI, C_MDI, C_ADX = "#39ff88", "#ff5252", "#d0a9f5"

LABEL_CN = {"HOLD": "持有", "B": "买入", "S": "卖出"}


# ================= 指标计算（口径移植自 stock_gui.py） =================

def sma_period(vals, n):
    out = [None] * len(vals)
    s = 0.0
    for i, v in enumerate(vals):
        s += v
        if i >= n:
            s -= vals[i - n]
        if i >= n - 1:
            out[i] = s / n
    return out


def ema(vals, n):
    out, k, e = [], 2 / (n + 1), None
    for v in vals:
        e = v if e is None else v * k + e * (1 - k)
        out.append(e)
    return out


def calc_boll(closes, n=BOLL_N, k=BOLL_K):
    mid = sma_period(closes, n)
    up = [None] * len(closes)
    low = [None] * len(closes)
    for i in range(n - 1, len(closes)):
        seg = closes[i - n + 1:i + 1]
        m = mid[i]
        sd = (sum((x - m) ** 2 for x in seg) / n) ** 0.5
        up[i] = m + k * sd
        low[i] = m - k * sd
    return mid, up, low


def calc_macd(closes, fast=MACD_FAST, slow=MACD_SLOW, signal=MACD_SIGNAL):
    dif = [a - b for a, b in zip(ema(closes, fast), ema(closes, slow))]
    dea_raw = ema(dif, signal)
    dea = [None] * (signal - 1) + dea_raw[signal - 1:]
    hist = [None if dd is None else 2 * (a - dd) for a, dd in zip(dif, dea)]
    return dif, dea, hist


def calc_kdj(rows, n=KDJ_N, m1=KDJ_M1, m2=KDJ_M2):
    ks, ds = [], []
    k = d = 50.0
    for i in range(len(rows)):
        seg = rows[max(0, i - n + 1):i + 1]
        lo = min(r["low"] for r in seg)
        hi = max(r["high"] for r in seg)
        rsv = (rows[i]["close"] - lo) / (hi - lo) * 100 if hi > lo else 50.0
        k = k * (m1 - 1) / m1 + rsv / m1
        d = d * (m2 - 1) / m2 + k / m2
        ks.append(k)
        ds.append(d)
    return ks, ds, [3 * a - 2 * b for a, b in zip(ks, ds)]


def _calc_rsi(closes, n):
    out = [None] * len(closes)
    if len(closes) <= n:
        return out
    gains = [max(closes[i] - closes[i - 1], 0) for i in range(1, len(closes))]
    losses = [max(closes[i - 1] - closes[i], 0) for i in range(1, len(closes))]
    ag, al = sum(gains[:n]) / n, sum(losses[:n]) / n
    out[n] = 100.0 if al == 0 else 100 - 100 / (1 + ag / al)
    for i in range(n + 1, len(closes)):
        ag = (ag * (n - 1) + gains[i - 1]) / n
        al = (al * (n - 1) + losses[i - 1]) / n
        out[i] = 100.0 if al == 0 else 100 - 100 / (1 + ag / al)
    return out


def calc_adx(rows, n=ADX_N, sm=ADX_SMOOTH):
    m = len(rows)
    pdi = [None] * m
    mdi = [None] * m
    adx = [None] * m
    if m < n + sm + 1:
        return pdi, mdi, adx
    tr_s = pdm_s = ndm_s = 0.0
    dxs = []
    for i in range(1, m):
        h, l = rows[i]["high"], rows[i]["low"]
        hp, lp = rows[i - 1]["high"], rows[i - 1]["low"]
        pc = rows[i - 1]["close"]
        up = h - hp
        dn = lp - l
        pdm = up if (up > dn and up > 0) else 0.0
        ndm = dn if (dn > up and dn > 0) else 0.0
        tr = max(h - l, abs(h - pc), abs(l - pc))
        if i <= n:
            tr_s += tr
            pdm_s += pdm
            ndm_s += ndm
        else:
            tr_s = tr_s - tr_s / n + tr
            pdm_s = pdm_s - pdm_s / n + pdm
            ndm_s = ndm_s - ndm_s / n + ndm
        if i >= n and tr_s > 0:
            pdi[i] = 100.0 * pdm_s / tr_s
            mdi[i] = 100.0 * ndm_s / tr_s
            s = pdi[i] + mdi[i]
            dxs.append(100.0 * abs(pdi[i] - mdi[i]) / s if s > 0 else 0.0)
            if len(dxs) >= sm:
                if adx[i - 1] is None:
                    adx[i] = sum(dxs[-sm:]) / sm
                else:
                    adx[i] = (adx[i - 1] * (sm - 1) + dxs[-1]) / sm
    return pdi, mdi, adx


def compute_indicators(bars):
    """对整段历史算指标；所有指标都只回看，切片显示不引入未来数据。"""
    closes = [b["close"] for b in bars]
    ind = {"ma%d" % n: v for n, v in calc_ma(closes).items()}
    bmid, bup, blow = calc_boll(closes)
    dif, dea, hist = calc_macd(closes)
    kk, dd, jj = calc_kdj(bars)
    pdi, mdi, adx = calc_adx(bars)
    ind.update({
        "boll_mid": bmid, "boll_up": bup, "boll_low": blow,
        "macd_dif": dif, "macd_dea": dea, "macd_hist": hist,
        "kdj_k": kk, "kdj_d": dd, "kdj_j": jj,
        "rsi6": _calc_rsi(closes, RSI_N1), "rsi12": _calc_rsi(closes, RSI_N2),
        "pdi": pdi, "mdi": mdi, "adx": adx,
    })
    return ind


def calc_ma(closes):
    return {n: sma_period(closes, n) for n in MA_COLORS}


# 训练样本落盘时携带的指标序列
IND_KEYS = ["ma5", "ma10", "ma20", "ma60",
            "boll_mid", "boll_up", "boll_low",
            "macd_dif", "macd_dea", "macd_hist",
            "kdj_k", "kdj_d", "kdj_j",
            "rsi6", "rsi12", "pdi", "mdi", "adx"]


# ================= 数据层（stock_cache.db 只读） =================

class MarketData:
    def __init__(self, path):
        self.conn = sqlite3.connect("file:%s?mode=ro" % path, uri=True)
        self._adj = {}

    def close(self):
        try:
            self.conn.close()
        except Exception:
            pass

    def industries(self):
        rows = self.conn.execute(
            "SELECT DISTINCT industry FROM stocks "
            "WHERE industry IS NOT NULL AND industry!='' AND industry!='ETF' "
            "AND (code LIKE 'sh%' OR code LIKE 'sz%' OR code LIKE 'bj%') "
            "ORDER BY industry").fetchall()
        return [r[0] for r in rows]

    def pool(self, industry=None):
        """候选股票池：(code, industry)。默认全 A 非 ETF（sh/sz/bj）。"""
        base = ("industry IS NOT NULL AND industry!='' AND industry!='ETF' "
                "AND (code LIKE 'sh%' OR code LIKE 'sz%' OR code LIKE 'bj%')")
        if industry:
            rows = self.conn.execute(
                "SELECT code,industry FROM stocks WHERE %s AND industry=?" % base,
                (industry,)).fetchall()
        else:
            rows = self.conn.execute(
                "SELECT code,industry FROM stocks WHERE %s" % base).fetchall()
        return [(r[0], r[1]) for r in rows]

    def adjust_k(self, code):
        if code not in self._adj:
            row = self.conn.execute(
                "SELECT k FROM adjust WHERE code=?", (code,)).fetchone()
            self._adj[code] = row[0] if row and row[0] and row[0] > 0 else None
        return self._adj[code]

    def bar_count(self, code):
        row = self.conn.execute(
            "SELECT COUNT(*) FROM daily_bars WHERE code=?", (code,)).fetchone()
        return row[0] if row else 0

    def stock_name(self, code):
        row = self.conn.execute(
            "SELECT name FROM stocks WHERE code=?", (code,)).fetchone()
        return row[0] if row else ""

    def bars(self, code):
        """库内为后复权，按 adjust 系数转乘法前复权展示（与 stock_predict 同口径）。"""
        rows = self.conn.execute(
            "SELECT date,open,high,low,close,vol FROM daily_bars "
            "WHERE code=? ORDER BY date", (code,)).fetchall()
        k = self.adjust_k(code)
        out = []
        for date, o, h, l, c, v in rows:
            if None in (o, h, l, c) or min(o, h, l, c) <= 0 or h < l:
                continue
            if k:
                o, h, l, c = o * k, h * k, l * k, c * k
            out.append({"date": date, "open": o, "high": h, "low": l,
                        "close": c, "vol": v or 0.0})
        return out


# ================= 配置 =================

def load_cfg():
    cp = configparser.ConfigParser()
    if not os.path.exists(INI_PATH):
        with open(INI_PATH, "w", encoding="utf-8") as f:
            f.write("[data]\ndb = %s\n\n[ind]\nwin = 60\nfb = 60\n" % DEFAULT_DB)
    cp.read(INI_PATH, encoding="utf-8")
    return (cp.get("data", "db", fallback=DEFAULT_DB),
            cp.getint("ind", "win", fallback=60),
            cp.getint("ind", "fb", fallback=60))


# ================= 主程序 =================

class App(tk.Tk):
    def __init__(self, db_path, win, fb):
        super().__init__()
        self.title(APP_TITLE)
        self.geometry("1280x880")
        self.configure(bg=DARK_BG)
        self.md = MarketData(db_path)
        self.win = win
        self.fb_len = fb              # 反馈：决策点之后展示的天数
        self.industry_filter = None
        self.pool = []
        self.stock = None
        self.slices = []              # [(start, end), ...] 窗口切片
        self.slice_pos = 0
        self.pending_label = None     # 反馈模式：已选未确认的标注
        self.labels_mem = []          # 本次(含续标)已确认的标注记录
        self.done_ids = set()         # 已标注/已跳过样本 id（含历史溯源）
        self.session_ts = time.strftime("%Y%m%d-%H%M%S")
        self.session_path = None
        self._fout = None
        self.prov_path = None
        self._geom = None
        os.makedirs(LABELS_DIR, exist_ok=True)
        self._load_history_ids()
        self._build_ui()
        self._apply_theme()
        self._resume_or_start()
        self.bind("<Key-h>", lambda e: self.do_label("HOLD"))
        self.bind("<Key-b>", lambda e: self.do_label("B"))
        self.bind("<Key-s>", lambda e: self.do_label("S"))
        self.bind("<Return>", lambda e: self.confirm())
        self.bind("<space>", lambda e: self.confirm())
        self.bind("<Key-n>", lambda e: self.skip_slice())
        self.bind("<Key-u>", lambda e: self.undo())
        self.bind("<Control-q>", lambda e: self.quit_and_save())
        self.protocol("WM_DELETE_WINDOW", self.quit_and_save)

    # ---------- 会话/落盘 ----------

    def _load_history_ids(self):
        """启动时扫描全部溯源文件，历史已标注样本不再重复出现。"""
        for p in glob.glob(os.path.join(LABELS_DIR, "溯源_*.jsonl")):
            try:
                with open(p, encoding="utf-8") as f:
                    for line in f:
                        line = line.strip()
                        if line:
                            try:
                                self.done_ids.add(json.loads(line)["id"])
                            except Exception:
                                pass
            except Exception:
                pass

    def _unfinished_sessions(self):
        out = []
        for p in sorted(glob.glob(os.path.join(LABELS_DIR, "session_*.jsonl"))):
            if not os.path.exists(p + ".done"):
                out.append(p)
        return out

    def _resume_or_start(self):
        unfinished = self._unfinished_sessions()
        if unfinished and messagebox.askyesno(
                APP_TITLE, "检测到未完成的会话（含 %d 个样本）。\n继续该会话吗？\n\n"
                "「否」将开新会话，旧会话保留待以后处理。"
                % self._count_lines(unfinished[-1])):
            self._resume(unfinished[-1])
        else:
            self._new_session()
        self._next_stock()

    @staticmethod
    def _count_lines(path):
        n = 0
        try:
            with open(path, encoding="utf-8") as f:
                n = sum(1 for line in f if line.strip())
        except Exception:
            pass
        return n

    def _new_session(self):
        self.session_path = os.path.join(
            LABELS_DIR, "session_%s.jsonl" % self.session_ts)
        self.prov_path = os.path.join(
            LABELS_DIR, "溯源_%s.jsonl" % self.session_ts)
        self._fout = open(self.session_path, "a", encoding="utf-8")

    def _resume(self, path):
        self.session_path = path
        self.prov_path = path.replace("session_", "溯源_")
        self._fout = open(path, "a", encoding="utf-8")
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                except Exception:
                    continue
                if rec.get("t") == "label":
                    self.labels_mem.append(rec)
                    self.done_ids.add(rec["id"])
                elif rec.get("t") == "skip":
                    self.done_ids.add(rec["id"])
                elif rec.get("t") == "undo":
                    self.done_ids.discard(rec["id"])
                    self.labels_mem = [r for r in self.labels_mem
                                       if r["id"] != rec["id"]]

    def _append(self, obj):
        """每条操作即时落盘 + fsync，防崩溃丢数据。"""
        self._fout.write(json.dumps(obj, ensure_ascii=False) + "\n")
        self._fout.flush()
        os.fsync(self._fout.fileno())

    def _append_prov(self, obj):
        try:
            with open(self.prov_path, "a", encoding="utf-8") as f:
                f.write(json.dumps(obj, ensure_ascii=False) + "\n")
        except Exception:
            pass

    def quit_and_save(self):
        """退出程序：汇总生成训练数据文件 + .done 标记。

        训练文件只留纯训练字段（industry/win/label/bars/ind），
        不含日期、代码、名称、id——身份与时间只存在于溯源文件。"""
        final_path = os.path.join(
            LABELS_DIR, "训练数据_%s.jsonl" % self.session_ts)
        try:
            with open(final_path, "w", encoding="utf-8") as f:
                for rec in self.labels_mem:
                    clean = {"industry": rec["industry"], "win": rec["win"],
                             "label": rec["label"], "bars": rec["bars"],
                             "ind": rec["ind"]}
                    f.write(json.dumps(clean, ensure_ascii=False) + "\n")
            with open(self.session_path + ".done", "w", encoding="utf-8") as f:
                json.dump({"finished": time.strftime("%Y-%m-%d %H:%M:%S"),
                           "samples": len(self.labels_mem)}, f, ensure_ascii=False)
        except Exception as e:
            messagebox.showerror(APP_TITLE, "保存失败：%s" % e)
            return
        self.md.close()
        self.destroy()
        print("已保存 %d 条训练数据 → %s" % (len(self.labels_mem), final_path))

    # ---------- 选股与切片 ----------

    def _make_slices(self, n):
        out, s = [], WARMUP
        while s + self.win <= n:
            out.append((s, s + self.win))
            s += self.win
        return out

    def _reload_pool(self):
        self.pool = self.md.pool(self.industry_filter)

    def _next_stock(self):
        """随机选股：数据量够 + 还有未标注切片。"""
        self.pending_label = None
        if not self.pool:
            self._reload_pool()
        if not self.pool:
            messagebox.showerror(APP_TITLE, "股票池为空（检查数据库/行业过滤）。")
            return
        for _ in range(PICK_TRIES):
            code, industry = random.choice(self.pool)
            if self.md.bar_count(code) < self.win + WARMUP:
                continue
            bars = self.md.bars(code)
            if len(bars) < self.win + WARMUP:
                continue
            slices = self._make_slices(len(bars))
            if not any("%s:%d" % (code, s) not in self.done_ids
                       for s, _e in slices):
                continue
            self.stock = {"code": code, "industry": industry or "未知",
                          "name": self.md.stock_name(code), "bars": bars,
                          "ind": compute_indicators(bars)}
            self.slices = slices
            self.slice_pos = 0
            self._skip_labeled()
            self._redraw()
            return
        messagebox.showwarning(APP_TITLE, "尝试 %d 次没找到合适的股票（池太小或都标完了）。"
                               % PICK_TRIES)

    def _skip_labeled(self):
        while self.slice_pos < len(self.slices) and (
                "%s:%d" % (self.stock["code"], self.slices[self.slice_pos][0])
                in self.done_ids):
            self.slice_pos += 1
        if self.slice_pos >= len(self.slices):
            self._next_stock()

    def _load_stock_code(self, code, jump_start):
        """撤销时跳回历史股票的某一段。"""
        industry = None
        for c, ind in self.pool:
            if c == code:
                industry = ind
                break
        bars = self.md.bars(code)
        if len(bars) < self.win + WARMUP:
            return
        self.stock = {"code": code, "industry": industry or "未知",
                      "name": self.md.stock_name(code), "bars": bars,
                      "ind": compute_indicators(bars)}
        self.slices = self._make_slices(len(bars))
        self.slice_pos = 0
        for i, (s, _e) in enumerate(self.slices):
            if s == jump_start:
                self.slice_pos = i
                break
        self._redraw()

    # ---------- 标注动作（判 → 反馈/改判 → 确认落盘） ----------

    def do_label(self, label):
        """无 pending：进入反馈模式；有 pending：改判（再按同键=确认）。
        fb=0 关闭反馈：选完直接确认落盘。"""
        if not self.stock or self.slice_pos >= len(self.slices):
            return
        if self.fb_len <= 0:
            self.pending_label = label
            self.confirm()
            return
        if self.pending_label == label:
            self.confirm()
            return
        self.pending_label = label
        self._redraw()

    def confirm(self):
        """反馈确认：正式落盘，进入下一段。"""
        if not self.pending_label or not self.stock \
                or self.slice_pos >= len(self.slices):
            return
        code = self.stock["code"]
        s, e = self.slices[self.slice_pos]
        label = self.pending_label
        bars = [[round(b["open"], 4), round(b["high"], 4), round(b["low"], 4),
                 round(b["close"], 4), round(b["vol"], 2)]
                for b in self.stock["bars"][s:e]]
        ind = {}
        for key in IND_KEYS:
            series = self.stock["ind"][key][s:e]
            ind[key] = [round(v, 4) if v is not None else None for v in series]
        rec = {"t": "label", "id": "%s:%d" % (code, s),
               "industry": self.stock["industry"], "win": self.win,
               "label": label, "bars": bars, "ind": ind,
               "ts": time.strftime("%Y-%m-%d %H:%M:%S")}
        self._append(rec)
        self._append_prov({"id": rec["id"], "code": code,
                           "name": self.stock["name"],
                           "date_start": self.stock["bars"][s]["date"],
                           "date_end": self.stock["bars"][e - 1]["date"],
                           "label": label})
        self.labels_mem.append(rec)
        self.done_ids.add(rec["id"])
        self.pending_label = None
        self.slice_pos += 1
        if self.slice_pos >= len(self.slices):
            self._next_stock()
        else:
            self._skip_labeled()
        self._redraw()

    def skip_slice(self):
        if not self.stock or self.slice_pos >= len(self.slices):
            return
        code = self.stock["code"]
        s = self.slices[self.slice_pos][0]
        sid = "%s:%d" % (code, s)
        self._append({"t": "skip", "id": sid})
        self._append_prov({"id": sid, "code": code,
                           "name": self.stock["name"],
                           "date_start": self.stock["bars"][s]["date"],
                           "date_end": self.stock["bars"][self.slices[self.slice_pos][1] - 1]["date"],
                           "label": "SKIP"})
        self.done_ids.add(sid)
        self.pending_label = None
        self.slice_pos += 1
        if self.slice_pos >= len(self.slices):
            self._next_stock()
        else:
            self._skip_labeled()
        self._redraw()

    def undo(self):
        if not self.labels_mem:
            return
        rec = self.labels_mem.pop()
        self.done_ids.discard(rec["id"])
        self._append({"t": "undo", "id": rec["id"]})
        code, start = rec["id"].rsplit(":", 1)
        self._load_stock_code(code, int(start))

    def change_stock(self):
        self._next_stock()
        self._redraw()

    def on_win_change(self):
        try:
            v = int(float(self.win_var.get()))
        except Exception:
            return
        v = max(20, min(250, v))
        if v == self.win:
            return
        self.win = v
        self.pending_label = None
        if self.stock:
            self.slices = self._make_slices(len(self.stock["bars"]))
            self.slice_pos = 0
            self._skip_labeled()
        self._redraw()

    def on_fb_change(self):
        try:
            v = int(float(self.fb_var.get()))
        except Exception:
            return
        self.fb_len = max(0, min(500, v))
        self._redraw()

    def on_industry_change(self, _evt=None):
        v = self.ind_var.get().strip()
        self.industry_filter = None if v in ("全部行业", "") else v
        self.pool = []
        self._next_stock()
        self._redraw()

    def toggle_sub(self, *_a):
        self._redraw()

    # ---------- 界面 ----------

    def _build_ui(self):
        top = ttk.Frame(self)
        top.pack(side=tk.TOP, fill=tk.X, padx=6, pady=4)

        self.industry_lab = tk.Label(top, text="行业：-", font=("", 14, "bold"),
                                     fg=ACCENT, bg=DARK_BG)
        self.industry_lab.pack(side=tk.LEFT, padx=(4, 12))

        tk.Label(top, text="窗口(天)", bg=DARK_BG, fg=FG_MAIN).pack(side=tk.LEFT)
        self.win_var = tk.StringVar(value=str(self.win))
        sb = ttk.Spinbox(top, from_=20, to=250, increment=5, width=6,
                         textvariable=self.win_var, command=self.on_win_change)
        sb.pack(side=tk.LEFT, padx=(2, 10))
        sb.bind("<Return>", lambda e: self.on_win_change())

        tk.Label(top, text="反馈(天)", bg=DARK_BG, fg=FG_MAIN).pack(side=tk.LEFT)
        self.fb_var = tk.StringVar(value=str(self.fb_len))
        fb = ttk.Spinbox(top, from_=0, to=500, increment=10, width=6,
                         textvariable=self.fb_var, command=self.on_fb_change)
        fb.pack(side=tk.LEFT, padx=(2, 10))
        fb.bind("<Return>", lambda e: self.on_fb_change())

        tk.Label(top, text="行业过滤", bg=DARK_BG, fg=FG_MAIN).pack(side=tk.LEFT)
        self.ind_var = tk.StringVar(value="全部行业")
        self.ind_cb = ttk.Combobox(top, textvariable=self.ind_var, width=14,
                                   state="readonly",
                                   values=["全部行业"] + self.md.industries())
        self.ind_cb.pack(side=tk.LEFT, padx=(2, 10))
        self.ind_cb.bind("<<ComboboxSelected>>", self.on_industry_change)

        ttk.Button(top, text="换一只股票", command=self.change_stock).pack(
            side=tk.LEFT, padx=2)
        ttk.Button(top, text="跳过此段(N)", command=self.skip_slice).pack(
            side=tk.LEFT, padx=2)
        ttk.Button(top, text="撤销(U)", command=self.undo).pack(side=tk.LEFT, padx=2)
        ttk.Button(top, text="保存并退出", command=self.quit_and_save).pack(
            side=tk.RIGHT, padx=2)

        self.progress_lab = tk.Label(top, text="", fg=AXIS_TXT, bg=DARK_BG)
        self.progress_lab.pack(side=tk.RIGHT, padx=10)

        # 标注按钮行：无 pending=直接判；有 pending=改判 + 确认
        mid = ttk.Frame(self)
        mid.pack(side=tk.TOP, fill=tk.X, padx=6, pady=2)
        self.btn_hold = tk.Button(mid, text="持有 (H)", command=lambda: self.do_label("HOLD"),
                                  font=("", 13, "bold"), width=11, height=1)
        self.btn_buy = tk.Button(mid, text="买入 (B)", command=lambda: self.do_label("B"),
                                 font=("", 13, "bold"), width=11, height=1)
        self.btn_sell = tk.Button(mid, text="卖出 (S)", command=lambda: self.do_label("S"),
                                  font=("", 13, "bold"), width=11, height=1)
        self.btn_hold.pack(side=tk.LEFT, padx=8, pady=2)
        self.btn_buy.pack(side=tk.LEFT, padx=8, pady=2)
        self.btn_sell.pack(side=tk.LEFT, padx=8, pady=2)
        self.btn_confirm = tk.Button(mid, text="确认 ✓ (Enter)",
                                     command=self.confirm,
                                     font=("", 13, "bold"), width=13, height=1)
        self.btn_confirm.pack_forget()
        self.pending_lab = tk.Label(mid, text="", font=("", 12, "bold"),
                                    bg=DARK_BG, fg=ACCENT)
        self.pending_lab.pack(side=tk.LEFT, padx=14)

        # 副图勾选行
        subs = ttk.Frame(self)
        subs.pack(side=tk.TOP, fill=tk.X, padx=6, pady=0)
        tk.Label(subs, text="副图：", bg=DARK_BG, fg=FG_MAIN).pack(side=tk.LEFT, padx=(8, 0))
        self.show = {}
        for name in ("VOL", "MACD", "KDJ", "RSI", "ADX"):
            var = tk.BooleanVar(value=True)
            self.show[name] = var
            ttk.Checkbutton(subs, text=name, variable=var,
                            command=self.toggle_sub).pack(side=tk.LEFT, padx=3)
        self.show_boll = tk.BooleanVar(value=True)
        ttk.Checkbutton(subs, text="主图BOLL", variable=self.show_boll,
                        command=self.toggle_sub).pack(side=tk.LEFT, padx=3)

        self.canvas = tk.Canvas(self, bg=BG, highlightthickness=0)
        self.canvas.pack(side=tk.TOP, fill=tk.BOTH, expand=True)
        self.canvas.bind("<Motion>", self._on_motion)
        self.canvas.bind("<Leave>", lambda e: self._clear_cross())
        self.canvas.bind("<Configure>", lambda e: self._redraw())

        self.status = tk.Label(self, text="", anchor="w", fg=AXIS_TXT, bg=DARK_BG)
        self.status.pack(side=tk.BOTTOM, fill=tk.X)
        self._cross = []

    def _apply_theme(self):
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except Exception:
            pass
        style.configure(".", background=DARK_BG, foreground=FG_MAIN,
                        fieldbackground=FIELD_BG, bordercolor=BTN_BORDER)
        style.configure("TFrame", background=DARK_BG)
        style.configure("TLabel", background=DARK_BG, foreground=FG_MAIN)
        style.configure("TCheckbutton", background=DARK_BG, foreground=FG_MAIN)
        style.map("TCheckbutton", background=[("active", DARK_BG)])
        style.configure("TButton", background=BTN_BG, foreground=BTN_FG,
                        bordercolor=BTN_BORDER, focuscolor=BTN_BORDER)
        style.map("TButton", background=[("active", "#2a2a2a")])
        style.configure("TCombobox", fieldbackground=FIELD_BG,
                        foreground=FG_MAIN, background=BTN_BG)
        style.configure("TSpinbox", fieldbackground=FIELD_BG,
                        foreground=FG_MAIN, background=BTN_BG,
                        buttonbackground=BTN_BG, bordercolor=BTN_BORDER)
        self.option_add("*TCombobox*Listbox.background", FIELD_BG)
        self.option_add("*TCombobox*Listbox.foreground", FG_MAIN)
        self.btn_hold.config(bg="#555555", fg="#ffffff",
                             activebackground="#777777")
        self.btn_buy.config(bg=UP, fg="#000000", activebackground="#ff6b6b")
        self.btn_sell.config(bg=DOWN, fg="#000000", activebackground="#6bffab")
        self.btn_confirm.config(bg=ACCENT, fg="#000000",
                                activebackground="#ffff80")

    # ---------- 绘图 ----------

    def _fmt_vol(self, v):
        if v >= 1e8:
            return "%.2f亿" % (v / 1e8)
        if v >= 1e4:
            return "%.1f万" % (v / 1e4)
        return "%.0f" % v

    def _fmt_price(self, v):
        if v is None:
            return "-"
        if v >= 100:
            return "%.1f" % v
        return "%.2f" % v

    def _clear_cross(self):
        for item in self._cross:
            self.canvas.delete(item)
        self._cross = []

    def _update_header(self):
        if not self.stock:
            self.industry_lab.config(text="行业：-")
            self.progress_lab.config(text="")
            return
        self.industry_lab.config(text="行业：%s" % self.stock["industry"])
        if self.slice_pos < len(self.slices):
            s, _e = self.slices[self.slice_pos]
            seg = "第 %d/%d 段" % (self.slice_pos + 1, len(self.slices))
            tip = "样本id %s:%d · 数据库只读，不联网" % (self.stock["code"], s)
        else:
            seg = "换股中…"
            tip = ""
        self.progress_lab.config(
            text="%s · 已确认 %d" % (seg, len(self.labels_mem)))
        self.status.config(text="  H/B/S=选择·改判  Enter/空格=确认  N=跳过  U=撤销  ·  " + tip)

        pending = self.pending_label
        if pending:
            self.btn_confirm.pack(side=tk.LEFT, padx=8, pady=2,
                                  before=self.pending_lab)
            self.pending_lab.config(
                text="当前判断：%s —— 对照后市，错了按 H/B/S 改判，对了按 Enter 确认"
                     % LABEL_CN[pending])
        else:
            self.btn_confirm.pack_forget()
            self.pending_lab.config(text="")

    def _redraw(self):
        self._clear_cross()
        cv = self.canvas
        cv.delete("all")
        self._update_header()
        if not self.stock or self.slice_pos >= len(self.slices):
            return
        s, e = self.slices[self.slice_pos]
        bars_all = self.stock["bars"]
        ind = self.stock["ind"]
        win = e - s

        # 反馈模式：决策点之后展示 fb_len 天剩余K线
        pending = self.pending_label
        reveal = 0
        if pending:
            reveal = min(self.fb_len, len(bars_all) - e)
        n_vis = win + reveal
        dec_i = win - 1                       # 决策点在可见区的索引

        W = max(cv.winfo_width(), 400)
        H = max(cv.winfo_height(), 300)
        pad_l, pad_r = 10, 70
        sub_names = [n for n in ("VOL", "MACD", "KDJ", "RSI", "ADX")
                     if self.show[n].get()]
        top_m, bot_m = 8, 24
        main_h = H * (0.45 if sub_names else 1.0) - top_m
        sub_h = (H - main_h - top_m - bot_m) / len(sub_names) if sub_names else 0
        plot_w = W - pad_l - pad_r
        step = plot_w / n_vis
        x = lambda i: pad_l + (i + 0.5) * step

        def panel(y0, y1, lo, hi, pad=0.06):
            rng = (hi - lo) or 1.0
            lo -= rng * pad
            hi += rng * pad
            yy = lambda v: y1 - (v - lo) / (hi - lo) * (y1 - y0)
            return yy

        def grid_frame(y0, y1, title):
            cv.create_rectangle(pad_l, y0, W - pad_r, y1, outline=GRID_C)
            for i in range(0, n_vis + 1, max(1, n_vis // 8)):
                xi = x(min(i, n_vis - 1))
                cv.create_line(xi, y0, xi, y1, fill=GRID_C)
            cv.create_text(pad_l + 4, y0 + 9, text=title, anchor="w",
                           fill=TITLE_TXT, font=("", 9, "bold"))

        def yaxis(y0, y1, yy, lo, hi, fmt=None):
            fmt = fmt or self._fmt_price
            for k in range(5):
                v = lo + (hi - lo) * k / 4
                cv.create_text(W - pad_r + 5, yy(v), text=fmt(v), anchor="w",
                               fill=AXIS_TXT, font=("", 9))

        # ---------- 主图 ----------
        y0 = top_m
        y1 = top_m + main_h
        vis = bars_all[s:s + n_vis]
        lo = min(b["low"] for b in vis)
        hi = max(b["high"] for b in vis)
        keys = ["boll_mid", "boll_up", "boll_low"] if self.show_boll.get() else []
        keys += ["ma5", "ma10", "ma20", "ma60"]
        for key in keys:
            vals = [v for v in ind[key][s:s + n_vis] if v is not None]
            if vals:
                lo = min(lo, min(vals))
                hi = max(hi, max(vals))
        yy = panel(y0, y1, lo, hi)

        # 反馈区底色（决策点之后）
        if reveal:
            cv.create_rectangle(x(dec_i + 0.5), y0, W - pad_r, y1,
                                fill=FIELD_BG, outline="")
        grid_frame(y0, y1, "K线 MA5/10/20/60%s%s" % (
            "  BOLL(20,2)" if self.show_boll.get() else "",
            "  ▶ 反馈区：决策后 %d 天" % reveal if reveal else ""))

        for i, b in enumerate(vis):
            up = b["close"] >= (vis[i - 1]["close"] if i > 0 else b["open"])
            col = UP if up else DOWN
            xi = x(i)
            bw = max(1.5, step * 0.65)
            cv.create_line(xi, yy(b["high"]), xi, yy(b["low"]),
                           fill=col, width=1)
            yo, yc = yy(b["open"]), yy(b["close"])
            top_, bot = min(yo, yc), max(yo, yc)
            if bot - top_ < 1:
                top_ = bot - 1
            if up:  # 阳线空心
                cv.create_rectangle(xi - bw / 2, top_, xi + bw / 2, bot,
                                    outline=col, width=1)
            else:
                cv.create_rectangle(xi - bw / 2, top_, xi + bw / 2, bot,
                                    fill=col, outline=col)
        for n, key in MA_COLORS.items():
            pts = [(x(i), yy(v)) for i, v in enumerate(ind["ma%d" % n][s:s + n_vis])
                   if v is not None]
            if len(pts) > 1:
                cv.create_line(pts, fill=MA_COLORS[n], width=1)
        if self.show_boll.get():
            for key, col, dash in (("boll_up", BOLL_BAND, (4, 3)),
                                   ("boll_mid", BOLL_MID, None),
                                   ("boll_low", BOLL_BAND, (4, 3))):
                pts = [(x(i), yy(v)) for i, v in enumerate(ind[key][s:s + n_vis])
                       if v is not None]
                if len(pts) > 1:
                    cv.create_line(pts, fill=col, dash=dash)
        yaxis(y0, y1, yy, lo, hi)

        # 决策点：竖线 + 决策收盘价基准线 + 标注记号
        dec_x = x(dec_i)
        cv.create_line(dec_x, y0, dec_x, y1, fill=ACCENT, dash=(4, 3), width=1)
        dec_close = bars_all[e - 1]["close"]
        cv.create_line(pad_l, yy(dec_close), W - pad_r, yy(dec_close),
                       fill=ACCENT, dash=(2, 4))
        cv.create_text(dec_x, y1 - 6, text="决策点", fill=ACCENT,
                       font=("", 10, "bold"), anchor="s")
        cv.create_rectangle(W - pad_r - 52, yy(dec_close) - 9,
                            W - pad_r - 2, yy(dec_close) + 9,
                            fill=ACCENT, outline=ACCENT)
        cv.create_text(W - pad_r - 27, yy(dec_close), text=self._fmt_price(dec_close),
                       fill="#000000", font=("", 9, "bold"))
        if pending:  # 记号：B 上三角 / S 下三角 / HOLD 空心方块
            mid_y = yy(dec_close)
            if pending == "B":
                pts = [dec_x, mid_y + 26, dec_x - 7, mid_y + 40, dec_x + 7, mid_y + 40]
                cv.create_polygon(pts, fill=UP, outline=UP)
            elif pending == "S":
                pts = [dec_x, mid_y - 26, dec_x - 7, mid_y - 40, dec_x + 7, mid_y - 40]
                cv.create_polygon(pts, fill=DOWN, outline=DOWN)
            else:
                cv.create_rectangle(dec_x - 6, mid_y - 6, dec_x + 6, mid_y + 6,
                                    outline="#dddddd", width=2)

        # ---------- 副图 ----------
        panels = []
        cy = top_m + main_h
        for name in sub_names:
            sy0, sy1 = cy, cy + sub_h
            cy = sy1
            panels.append((name, sy0, sy1))

        for name, sy0, sy1 in panels:
            if reveal:
                cv.create_rectangle(x(dec_i + 0.5), sy0, W - pad_r, sy1,
                                    fill=FIELD_BG, outline="")
            if name == "VOL":
                hi_v = max(b["vol"] for b in vis) or 1.0
                yy2 = panel(sy0, sy1, 0, hi_v, pad=0.02)
                grid_frame(sy0, sy1, "VOL")
                for i, b in enumerate(vis):
                    up = b["close"] >= (vis[i - 1]["close"] if i > 0 else b["open"])
                    cv.create_line(x(i), sy1, x(i), yy2(b["vol"]),
                                   fill=UP if up else DOWN, width=max(1.0, step * 0.5))
                cv.create_text(W - pad_r + 5, sy0 + 9, text=self._fmt_vol(hi_v),
                               anchor="w", fill=AXIS_TXT, font=("", 9))
            elif name == "MACD":
                vals = [v for key in ("macd_dif", "macd_dea", "macd_hist")
                        for v in ind[key][s:s + n_vis] if v is not None]
                lo_m, hi_m = min(vals or [0]), max(vals or [1])
                yy2 = panel(sy0, sy1, lo_m, hi_m, pad=0.05)
                grid_frame(sy0, sy1, "MACD(12,26,9)")
                if lo_m < 0 < hi_m:
                    cv.create_line(pad_l, yy2(0), W - pad_r, yy2(0), fill=GRID_C)
                for i, v in enumerate(ind["macd_hist"][s:s + n_vis]):
                    if v is None:
                        continue
                    cv.create_line(x(i), yy2(0), x(i), yy2(v),
                                   fill=UP if v >= 0 else DOWN,
                                   width=max(1.0, step * 0.5))
                for key, col in (("macd_dif", C_K), ("macd_dea", C_D)):
                    pts = [(x(i), yy2(v)) for i, v in enumerate(ind[key][s:s + n_vis])
                           if v is not None]
                    if len(pts) > 1:
                        cv.create_line(pts, fill=col)
                cv.create_text(W - pad_r + 5, sy0 + 9, text=self._fmt_price(hi_m),
                               anchor="w", fill=AXIS_TXT, font=("", 9))
            elif name == "KDJ":
                yy2 = panel(sy0, sy1, 0, 100, pad=0.03)
                grid_frame(sy0, sy1, "KDJ(9,3,3)")
                for gv in (20, 50, 80):
                    cv.create_line(pad_l, yy2(gv), W - pad_r, yy2(gv), fill=GRID_C)
                for key, col in (("kdj_k", C_K), ("kdj_d", C_D), ("kdj_j", C_J)):
                    pts = [(x(i), yy2(v)) for i, v in enumerate(ind[key][s:s + n_vis])
                           if v is not None]
                    if len(pts) > 1:
                        cv.create_line(pts, fill=col)
                cv.create_text(W - pad_r + 5, sy0 + 9, text="100", anchor="w",
                               fill=AXIS_TXT, font=("", 9))
                cv.create_text(W - pad_r + 5, sy1 - 9, text="0", anchor="w",
                               fill=AXIS_TXT, font=("", 9))
            elif name == "RSI":
                yy2 = panel(sy0, sy1, 0, 100, pad=0.03)
                grid_frame(sy0, sy1, "RSI(6/12)")
                for gv in (30, 50, 70):
                    cv.create_line(pad_l, yy2(gv), W - pad_r, yy2(gv), fill=GRID_C)
                for key, col in (("rsi6", C_K), ("rsi12", C_D)):
                    pts = [(x(i), yy2(v)) for i, v in enumerate(ind[key][s:s + n_vis])
                           if v is not None]
                    if len(pts) > 1:
                        cv.create_line(pts, fill=col)
                cv.create_text(W - pad_r + 5, sy0 + 9, text="100", anchor="w",
                               fill=AXIS_TXT, font=("", 9))
                cv.create_text(W - pad_r + 5, sy1 - 9, text="0", anchor="w",
                               fill=AXIS_TXT, font=("", 9))
            elif name == "ADX":
                vals = [v for key in ("pdi", "mdi", "adx")
                        for v in ind[key][s:s + n_vis] if v is not None]
                yy2 = panel(sy0, sy1, 0, max(vals or [100]), pad=0.05)
                grid_frame(sy0, sy1, "DMI +DI/-DI/ADX(14,14)")
                for key, col in (("pdi", C_PDI), ("mdi", C_MDI), ("adx", C_ADX)):
                    pts = [(x(i), yy2(v)) for i, v in enumerate(ind[key][s:s + n_vis])
                           if v is not None]
                    if len(pts) > 1:
                        cv.create_line(pts, fill=col)
                cv.create_text(W - pad_r + 5, sy0 + 9,
                               text=self._fmt_price(max(vals or [100])),
                               anchor="w", fill=AXIS_TXT, font=("", 9))

        # ---------- 底部「第k天」轴（不给日期） ----------
        for i in range(0, n_vis, max(1, n_vis // 8)):
            cv.create_text(x(i), H - bot_m / 2, text=str(i + 1), fill=AXIS_TXT,
                           font=("", 9))
        cv.create_text(W - pad_r, H - bot_m / 2, text="第k天", fill=AXIS_TXT,
                       font=("", 9), anchor="e")

        self._geom = {"pad_l": pad_l, "step": step, "win": win, "panels": panels,
                      "s": s, "e": e, "n_vis": n_vis, "reveal": reveal,
                      "dec_i": dec_i, "dec_close": dec_close}

    def _on_motion(self, evt):
        if not self._geom or not self.stock:
            return
        g = self._geom
        if self.slice_pos >= len(self.slices):
            return
        self._clear_cross()
        cv = self.canvas
        i = int((evt.x - g["pad_l"]) / g["step"])
        i = max(0, min(g["n_vis"] - 1, i))
        s = g["s"]
        bars = self.stock["bars"][s:s + g["n_vis"]]
        b = bars[i]
        prev_c = bars[i - 1]["close"] if i > 0 else b["open"]
        pct = (b["close"] / prev_c - 1) * 100 if prev_c else 0.0
        head = "第%d/%d天  开%s 高%s 低%s 收%s  %+.2f%%  量%s" % (
            i + 1, g["n_vis"], self._fmt_price(b["open"]),
            self._fmt_price(b["high"]), self._fmt_price(b["low"]),
            self._fmt_price(b["close"]), pct, self._fmt_vol(b["vol"]))
        if i > g["dec_i"]:  # 反馈区：相对决策点收盘的盈亏
            chg = (b["close"] / g["dec_close"] - 1) * 100
            col = UP if chg >= 0 else DOWN
            head = "第%d天（决策后第%d天）  收%s  决策后 %+.2f%%   %s" % (
                i + 1, i - g["dec_i"], self._fmt_price(b["close"]), chg, head)
        cv.create_rectangle(2, 2, 760, 26, fill=FIELD_BG, outline=GUIDE_C)
        cv.create_text(8, 15, anchor="w", font=("", 11, "bold"), fill=FG_MAIN,
                       text=head)

        ind = self.stock["ind"]

        def val(key):
            v = ind[key][s + i]
            return "-" if v is None else ("%.2f" % v)

        extra = []
        for name, sy0, sy1 in g["panels"]:
            if name == "MACD":
                extra.append("DIF%s DEA%s MACD%s" % (
                    val("macd_dif"), val("macd_dea"), val("macd_hist")))
            elif name == "KDJ":
                extra.append("K%s D%s J%s" % (val("kdj_k"), val("kdj_d"), val("kdj_j")))
            elif name == "RSI":
                extra.append("RSI6 %s / RSI12 %s" % (val("rsi6"), val("rsi12")))
            elif name == "ADX":
                extra.append("+DI%s -DI%s ADX%s" % (val("pdi"), val("mdi"), val("adx")))
            elif name == "VOL":
                extra.append("量 %s" % self._fmt_vol(b["vol"]))
        if self.show_boll.get():
            extra.append("BOLL %s/%s/%s" % (val("boll_mid"), val("boll_up"), val("boll_low")))
        if extra:
            txt = "   ".join(extra)
            wid = min(1200, max(400, 8 * len(txt)))
            cv.create_rectangle(2, 28, wid, 50, fill=FIELD_BG, outline=GUIDE_C)
            cv.create_text(8, 40, anchor="w", font=("", 10), fill=FG_MAIN, text=txt)
        self._cross = [
            cv.create_line(g["pad_l"], evt.y, g["pad_l"] + g["step"] * g["n_vis"],
                           evt.y, fill=CROSS_C, dash=(2, 2)),
            cv.create_line(evt.x, 2, evt.x, cv.winfo_height() - 22,
                           fill=CROSS_C, dash=(2, 2)),
        ]


def main():
    db_path, win, fb = load_cfg()
    if len(sys.argv) > 1:
        db_path = sys.argv[1]
    if not os.path.exists(db_path):
        root = tk.Tk()
        root.withdraw()
        messagebox.showerror("训练数据制作器", "找不到行情数据库：\n%s\n"
                             "可在 labeler.ini [data] db= 修改路径。" % db_path)
        sys.exit(1)
    App(db_path, win, fb).mainloop()


if __name__ == "__main__":
    main()
