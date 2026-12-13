import SkylineBounded

namespace SkylineCut
open OMA.S_oeis_a401614

theorem blocked_by_maximum {n H : ℕ} {h : Fin n → ℕ} {i p j : Fin n}
    (hm : ∀ k, h k ≤ H) (hp : h p = H) (ip : i < p) (pj : p < j)
    (low : h i < H ∨ h j < H) : ¬ Sees h i j := by
  have iz : (i : ℤ) < p := by exact_mod_cast ip
  have jz : (p : ℤ) < j := by exact_mod_cast pj
  have hi : (h i : ℤ) ≤ h p := by exact_mod_cast (hp ▸ hm i)
  have hj : (h j : ℤ) ≤ h p := by exact_mod_cast (hp ▸ hm j)
  apply blocks_of_strict_chord ip pj
  rcases low with hlow | hlow
  · have hlow' : (h i : ℤ) < h p := by rw [hp]; exact_mod_cast hlow
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj) (by omega)).trans_lt
      (mul_pos (sub_pos.mpr hlow') (by omega))
  · have hlow' : (h j : ℤ) < h p := by rw [hp]; exact_mod_cast hlow
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hlow') (by omega)).trans_le
      (mul_nonneg (sub_nonneg.mpr hi) (by omega))

/-- Every roof strictly between a visible lower endpoint and its neighbor is below H. -/
theorem no_maximum_between_low_visible {n H : ℕ} {h : Fin n → ℕ} {i j : Fin n}
    (hm : ∀ k, h k ≤ H) (hi : h i < H) (v : Sees h i j)
    (p : Fin n) (hp : (i < p ∧ p < j) ∨ (j < p ∧ p < i)) : h p < H := by
  have hbound := hm p
  by_contra! h'
  have eq : h p = H := by omega
  rcases hp with ⟨e,f⟩ | ⟨e,f⟩
  · exact blocked_by_maximum hm eq e f (Or.inl hi) v
  · exact blocked_by_maximum hm eq e f (Or.inr hi) (sees_symm v)

theorem degree_low_left_of_max {n H : ℕ} (h : Fin n → ℕ) {i p : Fin n}
    (hm : ∀ k, h k ≤ H) (hi : h i < H) (hp : h p = H) (ip : i < p) :
    deg h i = degIn h i (fun j => j ≤ p) :=
  deg_eq_degIn h i (fun _ v => le_of_not_gt
    (fun pj => blocked_by_maximum hm hp ip pj (Or.inl hi) v))

theorem degree_low_right_of_max {n H : ℕ} (h : Fin n → ℕ) {i p : Fin n}
    (hm : ∀ k, h k ≤ H) (hi : h i < H) (hp : h p = H) (pi : p < i) :
    deg h i = degIn h i (fun j => p ≤ j) :=
  deg_eq_degIn h i (fun _ v => le_of_not_gt
    (fun jp => blocked_by_maximum hm hp jp pi (Or.inr hi) (sees_symm v)))

theorem degree_low_in_max_gap {n H : ℕ} (h : Fin n → ℕ) {a i b : Fin n}
    (hm : ∀ k, h k ≤ H) (hi : h i < H)
    (ha : h a = H) (hb : h b = H) (ai : a < i) (ib : i < b) :
    deg h i = degIn h i (fun j => a ≤ j ∧ j ≤ b) :=
  deg_eq_degIn h i (fun _ v =>
    ⟨le_of_not_gt (fun ja => blocked_by_maximum hm ha ja ai (Or.inr hi) (sees_symm v)),
     le_of_not_gt (fun bj => blocked_by_maximum hm hb ib bj (Or.inl hi) v)⟩)

theorem degIn_filter_card {n : ℕ} (h : Fin n → ℕ) (i : Fin n) (P : Fin n → Prop)
    [DecidablePred fun j => Sees h i j ∧ P j] :
    degIn h i P = (Finset.univ.filter fun j => Sees h i j ∧ P j).card := by
  unfold degIn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem deg_filter_card {n : ℕ} (h : Fin n → ℕ) (i : Fin n)
    [DecidablePred (Sees h i)] :
    deg h i = (Finset.univ.filter (Sees h i)).card := by
  unfold deg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem degIn_partition {n : ℕ} (h : Fin n → ℕ) (i : Fin n)
    (P Q : Fin n → Prop) :
    degIn h i P = degIn h i (fun j => P j ∧ Q j) + degIn h i (fun j => P j ∧ ¬ Q j) := by
  classical
  rw [degIn_filter_card, degIn_filter_card, degIn_filter_card]
  let S : Finset (Fin n) := Finset.univ.filter fun j => Sees h i j ∧ P j
  let L : Finset (Fin n) := Finset.univ.filter fun j => Sees h i j ∧ P j ∧ Q j
  let R : Finset (Fin n) := Finset.univ.filter fun j => Sees h i j ∧ P j ∧ ¬ Q j
  change S.card = L.card + R.card
  have eq : L ∪ R = S := by
    ext j
    by_cases q : Q j <;> simp [S,L,R,q]
  have dj : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro j jl jr
    exact (Finset.mem_filter.mp jr).2.2.2 (Finset.mem_filter.mp jl).2.2.2
  rw [← eq, Finset.card_union_of_disjoint dj]

theorem degIn_top_count {n H : ℕ} (h : Fin n → ℕ) (p : Fin n)
    (hm : ∀ k, h k ≤ H) (hp : h p = H) :
    degIn h p (fun j => h j = H) = (topSites H h).card - 1 := by
  classical
  rw [degIn_filter_card, ← Finset.card_erase_of_mem ((mem_topSites h p).2 hp)]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,mem_topSites]
  exact ⟨fun ⟨v,hj⟩ => ⟨v.1.symm,hj⟩,
    fun ⟨ne,hj⟩ => ⟨sees_of_topSites hm hp hj ne.symm,hj⟩⟩

/-- Each maximum sees all other maxima and only its separately counted lower contacts. -/
theorem degree_top_split {n H : ℕ} (h : Fin n → ℕ) (p : Fin n)
    (hm : ∀ k, h k ≤ H) (hp : h p = H) :
    deg h p = (topSites H h).card - 1 + degIn h p (fun j => h j < H) := by
  have e := degIn_partition h p (fun _ => True) (fun j => h j = H)
  have e₁ : deg h p = degIn h p (fun _ => True) := deg_eq_degIn h p (fun _ _ => trivial)
  have e₂ : degIn h p (fun j => True ∧ h j = H) = degIn h p (fun j => h j = H) :=
    degIn_eq_of_iff h p (fun _ _ => by simp)
  have e₃ : degIn h p (fun j => True ∧ h j ≠ H) = degIn h p (fun j => h j < H) := by
    apply degIn_eq_of_iff
    intro j _
    have hj := hm j
    simp only [true_and]
    omega
  rw [←e₁,e₂,e₃,degIn_top_count h p hm hp] at e
  exact e

theorem degree_top_contact_sides {n H : ℕ} (h : Fin n → ℕ) (p : Fin n) :
    degIn h p (fun j => h j < H) =
      degIn h p (fun j => h j < H ∧ j < p) +
      degIn h p (fun j => h j < H ∧ p < j) := by
  rw [degIn_partition h p (fun j => h j < H) (fun j => j < p)]
  congr 1
  apply degIn_eq_of_iff
  intro j hj
  exact and_congr_right (fun _ =>
    ⟨fun nj => lt_of_le_of_ne (le_of_not_gt nj) hj.1,
     fun pj => not_lt_of_ge pj.le⟩)

theorem lower_left_contact_local {n H : ℕ} (h : Fin n → ℕ) {a p : Fin n}
    (hm : ∀ k, h k ≤ H) (ha : h a = H) (ap : a < p) :
    degIn h p (fun j => h j < H ∧ j < p) =
      degIn h p (fun j => h j < H ∧ j < p ∧ a < j) := by
  apply degIn_eq_of_iff
  intro j vis
  constructor
  · rintro ⟨low,jp⟩
    refine ⟨low,jp,lt_of_not_ge ?_⟩
    intro ja
    rcases lt_or_eq_of_le ja with hja | rfl
    · exact blocked_by_maximum hm ha hja ap (Or.inl low) (sees_symm vis)
    · omega
  · exact fun h => ⟨h.1,h.2.1⟩

theorem lower_right_contact_local {n H : ℕ} (h : Fin n → ℕ) {p b : Fin n}
    (hm : ∀ k, h k ≤ H) (hb : h b = H) (pb : p < b) :
    degIn h p (fun j => h j < H ∧ p < j) =
      degIn h p (fun j => h j < H ∧ p < j ∧ j < b) := by
  apply degIn_eq_of_iff
  intro j vis
  constructor
  · rintro ⟨low,pj⟩
    refine ⟨low,pj,lt_of_not_ge ?_⟩
    intro bj
    rcases lt_or_eq_of_le bj with hbj | rfl
    · exact blocked_by_maximum hm hb pb hbj (Or.inr low) vis
    · omega
  · exact fun h => ⟨h.1,h.2.1⟩

theorem degIn_add_visible_point {n : ℕ} (h : Fin n → ℕ) (i q : Fin n)
    (P : Fin n → Prop) (v : Sees h i q) (hq : ¬ P q) :
    degIn h i (fun j => j = q ∨ P j) = degIn h i P + 1 := by
  classical
  rw [degIn_filter_card,degIn_filter_card]
  have eq : (Finset.univ.filter fun j => Sees h i j ∧ (j = q ∨ P j)) =
      insert q (Finset.univ.filter fun j => Sees h i j ∧ P j) := by
    ext j
    by_cases e : j = q
    · subst j; simp [v]
    · simp [e]
  have nh : q ∉ Finset.univ.filter (fun j => Sees h i j ∧ P j) := by simp [hq]
  rw [eq,Finset.card_insert_of_notMem nh]

/-- Consecutive maximum roofs of a gap contribute one to each other's local endpoint degree.
All other local contributions are exactly the lower contacts in the open gap. -/
theorem top_gap_endpoint_contributions {n H : ℕ} (h : Fin n → ℕ) {a b : Fin n}
    (hm : ∀ k, h k ≤ H) (ha : h a = H) (hb : h b = H) (ab : a < b)
    (interior : ∀ j, a < j → j < b → h j < H) :
    (degIn h a (fun j => a ≤ j ∧ j ≤ b) = degIn h a (fun j => a < j ∧ j < b) + 1) ∧
    (degIn h b (fun j => a ≤ j ∧ j ≤ b) = degIn h b (fun j => a < j ∧ j < b) + 1) ∧
    (∀ j, a < j → j < b → h j < H) := by
  have hv := sees_of_topSites hm ha hb ab.ne
  refine ⟨?_,?_,interior⟩
  · calc
      _ = degIn h a (fun j => j = b ∨ a < j ∧ j < b) := by
        apply degIn_eq_of_iff
        intro j w
        constructor
        · rintro ⟨aj,jb⟩
          rcases lt_or_eq_of_le jb with jlt | rfl
          · exact Or.inr ⟨lt_of_le_of_ne aj w.1,jlt⟩
          · exact Or.inl rfl
        · rintro (rfl|⟨aj,jb⟩)
          · exact ⟨ab.le,le_rfl⟩
          · exact ⟨aj.le,jb.le⟩
      _ = _ := degIn_add_visible_point h a b _ hv (fun c => (lt_irrefl b) c.2)
  · calc
      _ = degIn h b (fun j => j = a ∨ a < j ∧ j < b) := by
        apply degIn_eq_of_iff
        intro j w
        constructor
        · rintro ⟨aj,jb⟩
          rcases lt_or_eq_of_le aj with jlt | rfl
          · exact Or.inr ⟨jlt,lt_of_le_of_ne jb w.1.symm⟩
          · exact Or.inl rfl
        · rintro (rfl|⟨aj,jb⟩)
          · exact ⟨le_rfl,ab.le⟩
          · exact ⟨aj.le,jb.le⟩
      _ = _ := degIn_add_visible_point h b a _ (sees_symm hv) (fun c => (lt_irrefl a) c.1)

end SkylineCut
