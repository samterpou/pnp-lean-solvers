# Kernel feasibility for a reflective AG25 checker (2026-12-19)

Constraint: og's Lean check refuses `native_decide` (pequalnp-proofs PR template; .pnp contexts), so every evaluation must run
in the kernel. Probe: `loop n 0 = v` where each step is mul, land and mod on Nat (GMP-accelerated in the kernel).

| steps | tactic | time (incl. ~6 s startup) |
|---|---|---|
| 1e3, 1e4, 1e5 | decide | 13 s for all three |
| 1e6 | decide | fails: elaborator heartbeat cap (whnf) |
| 1e6 | decide +kernel, maxHeartbeats 0 | 58 s, so about 20k steps/s |
| 1e7 | decide +kernel | not completed: used enough RAM to trip the memory guard (killed); stay at or below about 1e6 per proof |

## What this implies
- A per-piece budget of about 1e6 kernel steps (one minute) is fine; 1e7 (about 10 min) is the practical ceiling.
- Scoring all 360,905 closed boxes against one dual vector costs about 1e7 steps, so a "max over every box" check per
  certificate is too slow to repeat across 3000 pieces. A single shared lemma that costs about 1e7 once (for example
  "this list holds every closed box") is affordable.
- So per-piece certificates must avoid full box enumeration. Options:
  (a) a branch-and-bound tree over row sets whose node bounds are cheap and whose size is small;
  (b) group boxes into a few hundred classes with a precomputed (once-proved) bound per class, so a certificate check is
      linear in the number of classes;
  (c) exploit each piece's fixed boxes, which already shrink the candidate set a lot.
- Also needed: `decide +kernel` and `set_option maxHeartbeats 0` must be accepted by og's checker (to verify).
