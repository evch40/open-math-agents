import Lean.Elab.Tactic.Omega

namespace Rule782Glue

abbrev Clock (s : Nat → Bool) : Prop :=
  ∀ t, 22 ≤ t → s t = decide (t % 4 = 1 ∨ t % 4 = 2)

theorem noRepeat {s : Nat → Bool} (h : Clock s) (t : Nat) (ht : 22 ≤ t)
    (x : s t = true) : s (t+2) = false := by
  rw [h t ht] at x
  rw [h (t+2) (by omega)]
  have hx := of_decide_eq_true x
  apply decide_eq_false
  omega

theorem noSkip {s : Nat → Bool} (h : Clock s) (t : Nat) (ht : 22 ≤ t)
    (odd : t % 2 = 1) (x : s t = false) : s (t+2) = true := by
  rw [h t ht] at x
  rw [h (t+2) (by omega)]
  have hx := of_decide_eq_false x
  apply decide_eq_true
  omega

theorem support {s f : Nat → Bool} (h : Clock s)
    (drive : ∀ t, 22 ≤ t → s (t+2) = (s t ^^ f t)) :
    ∀ t, 22 ≤ t → f t = true := by
  intro t ht
  have step := drive t ht
  rw [h (t+2) (by omega), h t ht] at step
  cases e : f t
  · rw [e, Bool.xor_false] at step
    have e' := decide_eq_decide.mp step
    omega
  · rfl

theorem phase_one_of_four_periodic {s : Nat → Bool} {b : Bool} (hbase : s 25 = b)
    (hstep : ∀ t, 22 ≤ t → t % 4 = 1 → s (t+4) = s t) :
    ∀ t, 22 ≤ t → t % 4 = 1 → s t = b := by
  have hk : ∀ k, s (25+4*k) = b := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
      rw [show 25+4*(k+1) = (25+4*k)+4 by omega,
        hstep _ (by omega) (by omega), ih]
  intro t ht hp
  have he : t = 25 + 4*((t-25)/4) := by omega
  rw [he]
  exact hk _

end Rule782Glue
