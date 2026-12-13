import SkylineCut

namespace SkylineCut
open OMA.S_oeis_a401614

theorem degree_between_two_cuts {n : ℕ} (h : Fin n → ℕ) (p q i : Fin n)
    (hP : IsVisibilityCut h p) (hQ : IsVisibilityCut h q)
    (hiP : p < i) (hiQ : i < q) :
    deg h i = degIn h i (fun j => p ≤ j ∧ j ≤ q) :=
  deg_eq_degIn h i (fun _ v =>
    ⟨le_of_not_gt (fun jp => hP jp hiP (sees_symm v)),
     le_of_not_gt (fun qj => hQ hiQ qj v)⟩)

theorem degree_at_first_cut {n : ℕ} (h : Fin n → ℕ) (p q : Fin n)
    (pq : p < q) (hQ : IsVisibilityCut h q) :
    deg h p = degIn h p (fun j => j ≤ p) + degIn h p (fun j => p ≤ j ∧ j ≤ q) := by
  rw [degree_cut_add h p]
  congr 1
  apply degIn_eq_of_iff
  intro j v
  exact ⟨fun jp => ⟨jp,le_of_not_gt (fun qj => hQ pq qj v)⟩, And.left⟩

theorem degree_at_second_cut {n : ℕ} (h : Fin n → ℕ) (p q : Fin n)
    (pq : p < q) (hP : IsVisibilityCut h p) :
    deg h q = degIn h q (fun j => p ≤ j ∧ j ≤ q) + degIn h q (fun j => q ≤ j) := by
  rw [degree_cut_add h q]
  congr 1
  apply degIn_eq_of_iff
  intro j v
  exact ⟨fun jq => ⟨le_of_not_gt (fun jp => hP jp pq (sees_symm v)),jq⟩, And.right⟩

/-- This is the exact three-block validity test for a proposed shortening:
the same neighbor set controls a non-boundary vertex, and degrees at the two
overlaps add. After replacing a middle block, certifying new cuts and matching
old overlap degrees suffices, with no assumption that local validity survives. -/
theorem valid_iff_two_cuts {n : ℕ} (h : Fin n → ℕ) (p q : Fin n)
    (pq : p < q) (hP : IsVisibilityCut h p) (hQ : IsVisibilityCut h q) :
    Valid h ↔
      (∀ i, i < p → degIn h i (fun j => j ≤ p) = h i) ∧
      (∀ i, p < i → i < q → degIn h i (fun j => p ≤ j ∧ j ≤ q) = h i) ∧
      (∀ i, q < i → degIn h i (fun j => q ≤ j) = h i) ∧
      degIn h p (fun j => j ≤ p) + degIn h p (fun j => p ≤ j ∧ j ≤ q) = h p ∧
      degIn h q (fun j => p ≤ j ∧ j ≤ q) + degIn h q (fun j => q ≤ j) = h q := by
  constructor
  · intro hv
    exact ⟨fun i hi => (degree_left_of_cut h p i hP hi).symm.trans (hv i),
      fun i h1 h2 => (degree_between_two_cuts h p q i hP hQ h1 h2).symm.trans (hv i),
      fun i hi => (degree_right_of_cut h q i hQ hi).symm.trans (hv i),
      (degree_at_first_cut h p q pq hQ).symm.trans (hv p),
      (degree_at_second_cut h p q pq hP).symm.trans (hv q)⟩
  · rintro ⟨hL,hM,hR,hp,hq⟩ i
    rcases lt_trichotomy i p with hi | e | hi
    · exact (degree_left_of_cut h p i hP hi).trans (hL i hi)
    · subst i; exact (degree_at_first_cut h p q pq hQ).trans hp
    · rcases lt_trichotomy i q with hi' | e | hi'
      · exact (degree_between_two_cuts h p q i hP hQ hi hi').trans (hM i hi hi')
      · subst i; exact (degree_at_second_cut h p q pq hP).trans hq
      · exact (degree_right_of_cut h q i hQ hi').trans (hR i hi')

end SkylineCut
