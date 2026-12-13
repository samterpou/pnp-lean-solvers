"""fallback2: try many finishers in ONE Lean compile (one Mathlib load).
usage: python fallback2.py <Main.orig> <scratch.lean> <out Main.lean>
Each candidate is a copy of the task theorem (renamed _cN) with its own maxHeartbeats.
exact? candidates: the "Try this:" suggestion replaces the search in the final file.
Exit 0 and write <out> if some candidate compiles cleanly; exit 1 otherwise."""
import glob, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tactics import BASE, witnesses  # noqa: E402

L = os.environ.get("LEAN_PROJECT", os.getcwd())  # a Lake project with Mathlib
import shutil
LAKE = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
EXTRA = [
    "grind",
    "(intros; grind)",
    "(dsimp only; intros; grind)",
    "(dsimp only; intros; simp_all; grind)",
    "(dsimp only; decide)",
    "(dsimp only; intros; simp_all)",
    "(dsimp only; intros; aesop)",
    "(dsimp only; intros; omega)",
    "(dsimp only; intros; nlinarith)",
    "(dsimp only; intros; norm_num; grind)",
    "(intros; simp_all; grind)",
    "(dsimp only; intros; constructor <;> grind)",
    "(dsimp only; intros; refine ⟨?_, ?_⟩ <;> grind)",
    "(intros; first | decide | omega | (simp; done) | tauto)",
    "(intros; simp_all)",
    "(intros; aesop)",
    "(intros; norm_num [Finset.sum_range_succ, Finset.prod_range_succ])",
    "(intros; simp [Finset.sum_range_succ, Finset.prod_range_succ]; ring)",
    "(intros; norm_num)",
    "(intros; positivity)",
    "(intros; field_simp; ring)",
    "(intros; simp_all; nlinarith)",
    "(intros; push_cast; ring)",
    "(intros; decide +kernel)",
    "(intros; simp only [Bool.forall_bool, Bool.exists_bool] at *; decide +kernel)",
    "(intros; constructor <;> intros <;> simp_all <;> omega)",
    "(intros; tauto)",
]


def analogues(stmt, top=4, thresh=0.45):
    """proof transfer by analogy: proof bodies of already-proved rows (v2/exact/*.lean) whose statements share
    the most tokens with this one (Jaccard >= thresh). Each body is returned with its original indentation."""
    here = os.path.dirname(os.path.abspath(__file__))
    tok = lambda x: set(re.findall(r"[A-Za-z_][\w.']*|\d+|[^\s\w]", x))
    me = tok(stmt)
    scored = []
    for f in glob.glob(os.path.join(os.environ.get("PROOF_CORPUS", os.path.join(here, "exact")), "*.lean")):
        try:
            t = open(f, encoding="utf-8").read()
        except OSError:
            continue
        k = t.find(":= by\n")
        s0 = t.rfind("\ntheorem ", 0, k)
        if k < 0 or s0 < 0:
            continue
        other = tok(t[s0:k].split(":", 1)[-1])
        j = len(me & other) / max(1, len(me | other))
        body = t[k + len(":= by\n"):].rstrip()
        if thresh <= j < 0.98 and body and "sorry" not in body and "theorem " not in body:
            scored.append((j, body))
    scored.sort(key=lambda x: -x[0])
    out, seen = [], set()
    for j, b in scored:
        if b not in seen:
            seen.add(b); out.append(b)
        if len(out) >= top:
            break
    return out


def main(orig, scratch, out):
    text = open(orig, encoding="utf-8").read()
    k = text.rfind(":= by\n  sorry")
    if k < 0:
        sys.exit(1)
    s = text.rfind("\ntheorem ", 0, k) + 1
    thm = text[s:k]
    name = thm.split()[1]
    stmt = thm.split(":", 1)[1] if ":" in thm else ""
    tacs, seen = [], set()
    lp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "learned_tactics.txt")
    learned = [f"({l.strip()})" for l in open(lp, encoding="utf-8")] if os.path.exists(lp) else []
    for t in EXTRA + BASE + learned[-40:]:
        if t not in seen:
            seen.add(t); tacs.append(t)
    try:
        for w in witnesses(" ".join(stmt.split()))[:6]:
            tacs.append(f"(intros; exact ⟨fun ⟨_, _⟩ => by omega, fun h => ⟨{w}, by omega⟩⟩)")
    except Exception:
        pass
    for b in analogues(" ".join(stmt.split())):
        tacs.append("@@BODY@@" + b)
    pre, body, ranges = text[:s], [], []
    line = pre.count("\n") + 1
    for i, t in enumerate(tacs):
        hb = 400000 if "grind" in t else 200000
        tb = t[len("@@BODY@@"):] if t.startswith("@@BODY@@") else "  " + t
        c = f"set_option maxHeartbeats {hb} in\n" + thm.replace(name, f"{name}_c{i}", 1) + f":= by\n{tb}\n\n"
        n = c.count("\n")
        ranges.append((line, line + n - 1))
        body.append(c); line += n
    open(scratch, "w", encoding="utf-8", newline="\n").write(pre + "".join(body) + text[s:])
    try:
        r = subprocess.run([LAKE, "env", "lean", os.path.basename(scratch)], cwd=L, timeout=900,
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
    except subprocess.TimeoutExpired:
        print("  fallback2: compile timed out"); sys.exit(1)
    outp = r.stdout + r.stderr
    errs = [int(m.group(1)) for m in re.finditer(r"\.lean:(\d+):\d+: error", outp)]
    if not re.search(r"declaration uses .sorry.", outp):   # the untouched original must be seen: proves the file compiled through
        print("  fallback2: compile did not run through:", outp[-300:]); sys.exit(1)
    for i, (a, b) in enumerate(ranges):
        if any(a <= e <= b for e in errs):
            continue
        t = tacs[i]
        if "exact?" in t:
            m = None
            for mm in re.finditer(r"\.lean:(\d+):\d+: (?:info|warning): Try this:\s*\n?\s*(?:\[apply\] )?(.*)", outp):
                if a <= int(mm.group(1)) <= b:
                    m = mm.group(2).strip(); break
            if not m or "sorry" in m or "_c" in m:
                continue
            t = t.replace("exact?", m)
        tb = t[len("@@BODY@@"):] if t.startswith("@@BODY@@") else "  " + t
        open(out, "w", encoding="utf-8", newline="\n").write(text[:k] + ":= by\n" + tb + "\n")
        print(f"  fallback2 ok: {'analogy: ' if t.startswith('@@BODY@@') else ''}{tb.strip()[:120]}"); sys.exit(0)
    print(f"  fallback2: none of {len(tacs)} candidates closed it")
    # second pass: library search alone (its "Try this" carries no position, so it gets its own compile)
    open(scratch, "w", encoding="utf-8", newline="\n").write(text[:k] + ":= by\n  intros; exact?\n")
    try:
        r = subprocess.run([LAKE, "env", "lean", os.path.basename(scratch)], cwd=L, timeout=600,
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
    except subprocess.TimeoutExpired:
        sys.exit(1)
    o = r.stdout + r.stderr
    m = re.search(r"Try this:\s*\n?\s*(?:\[apply\] )?(.*)", o)
    if m and not re.search(r"\.lean:\d+:\d+: error", o) and "sorry" not in m.group(1):
        t = "intros; " + m.group(1).strip()
        open(out, "w", encoding="utf-8", newline="\n").write(text[:k] + ":= by\n  " + t + "\n")
        print(f"  fallback2 ok (exact?): {t[:120]}"); sys.exit(0)
    sys.exit(1)


if __name__ == "__main__":
    main(*sys.argv[1:4])
