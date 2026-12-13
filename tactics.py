"""Tactic cascade (BASE) and witness guesses shared by fallback2.py."""
import re


def split_top(s, sep):
    """split s at top-level occurrences of sep (outside parentheses/brackets)."""
    d, parts, cur, i = 0, [], "", 0
    while i < len(s):
        c = s[i]
        if c in "([{⟨":
            d += 1
        elif c in ")]}⟩":
            d -= 1
        if d == 0 and s.startswith(sep, i):
            parts.append(cur); cur = ""; i += len(sep); continue
        cur += c; i += 1
    parts.append(cur)
    return parts


def strip_parens(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        d = 0
        for i, c in enumerate(s):
            d += c == "("; d -= c == ")"
            if d == 0 and i < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


def witnesses(st):
    """candidate witness terms for a top-level `(∃ x : T, body) ↔ rhs`."""
    body = st
    # drop leading binders/hyps: take the last top-level ↔
    core = body.split(",", 1)[1] if body.startswith("∀") else body
    core = strip_parens(split_top(core.strip(), " → ")[-1])
    parts = split_top(core, " ↔ ")
    if len(parts) != 2:
        return []
    lhs, rhs = strip_parens(parts[0].split("→")[-1] if False else parts[0]), strip_parens(parts[1])
    # lhs may still carry hypotheses "a < b → c < d → ((∃ ..."
    lhs = strip_parens(split_top(lhs, " → ")[-1])
    m = re.match(r"∃ (\w+) : [ℤℚℕ\w]+, (.*)", lhs)
    if not m:
        return []
    v, b = m.group(1), m.group(2)
    cands = []
    for conj in split_top(rhs, " ∧ "):
        le = split_top(strip_parens(conj), " ≤ ")
        if len(le) == 2:
            cands.append(strip_parens(le[0]))
            cands.append(strip_parens(le[1]))
    for conj in split_top(strip_parens(b), " ∧ "):
        eq = split_top(strip_parens(conj), " = ")
        if len(eq) == 2:
            l, r = strip_parens(eq[0]), strip_parens(eq[1])
            for x, y in ((l, r), (r, l)):
                if x == v:
                    cands.append(y)
                mm = re.fullmatch(re.escape(v) + r" \+ (\w+)", x)
                if mm:
                    cands.append(f"({y}) - {mm.group(1)}")
                mm = re.fullmatch(re.escape(v) + r" - (\w+)", x)
                if mm:
                    cands.append(f"({y}) + {mm.group(1)}")
    seen, out = set(), []
    for c in cands:
        if c and c not in seen and v not in re.findall(r"\w+", c):
            seen.add(c); out.append(c)
    return out[:12]


BASE = [
    "(intros; omega)",
    "(intros; ring1)",
    "(intros; dsimp only; ring1)",
    "decide",
    "(intros; simp [Bool.exists_bool, Bool.forall_bool])",
    "(intros; simp only [Bool.exists_bool, Bool.forall_bool]; itauto!)",
    "(intros; simp only [Bool.exists_bool, Bool.forall_bool, Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_not]; itauto!)",
    "(intros; simp [Bool.exists_bool, Bool.forall_bool] <;> tauto)",
    "(intros; simp only [Bool.exists_bool, Bool.forall_bool, Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false, Bool.true_xor, Bool.false_xor, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.not_not]; tauto)",
    "(intros; constructor <;> intro h <;> omega)",
    "(intros; simp only [Bool.exists_bool, Bool.forall_bool] at * <;> decide)",
    "(intros; simp only [Bool.exists_bool, Bool.forall_bool, Bool.not_true, Bool.not_false] at * <;> tauto)",
    "(intros; cases ‹Bool› <;> simp_all <;> tauto)",
    "(intros; simp_all <;> omega)",
    "(intros; constructor <;> intro h <;> linarith)",
    "(intros; ext <;> simp <;> ring)",
    "(intros; simp; ring)",
    "(intros; nlinarith)",
    "(intros; (try simp only [Set.mem_setOf_eq, Set.mem_image, Pi.add_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at *); aesop (add safe (by omega)) (add norm simp Pi.add_apply))",
    "(intros; exact ⟨fun h => by have h1 := h _ le_rfl (by assumption); have h2 := h _ (by assumption) le_rfl; omega, fun h t _ _ => by omega⟩)",
]
