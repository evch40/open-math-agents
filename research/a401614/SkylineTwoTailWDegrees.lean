import SkylineTwoTailDegrees

namespace SkylineTwoTail
open OMA.S_oeis_a401614 SkylineCut

private theorem sees_W_first_iff (k : ℕ) {i j : Fin (N k)}
    (wi : LeftW k i) (wj : LeftW k j) (hL : i.val ≤ k+1) :
    Sees (roof k) i j ↔ i ≠ j ∧ (j.val ≤ k+1 ∨ (i=U k ∧ j=V k)) := by
  rcases lt_trichotomy i j with ij|rfl|ji
  · rw [sees_W_ordered k wi wj ij]
    have bad : ¬ k+2 ≤ i.val := by omega
    simp [ij.ne,bad]
  · simp [Sees]
  · have v : j.val < i.val := ji
    have jl : j.val ≤ k+1 := by omega
    refine ⟨fun _ => ⟨ji.ne.symm,Or.inl jl⟩,fun _ => ?_⟩
    exact sees_symm ((sees_W_ordered k wj wi ji).2 (Or.inl hL))

private theorem sees_W_last_iff (k : ℕ) {i j : Fin (N k)}
    (wi : LeftW k i) (wj : LeftW k j) (hR : k+2 ≤ i.val) :
    Sees (roof k) i j ↔ i ≠ j ∧ (k+2 ≤ j.val ∨ (i=V k ∧ j=U k)) := by
  rcases lt_trichotomy i j with ij|rfl|ji
  · have v : i.val < j.val := ij
    have jr : k+2 ≤ j.val := by omega
    exact ⟨fun _ => ⟨ij.ne,Or.inl jr⟩,fun _ =>
      (sees_W_ordered k wi wj ij).2 (Or.inr (Or.inl hR))⟩
  · simp [Sees]
  · have hb : ¬ i.val ≤ k+1 := by omega
    have e := sees_W_ordered k wj wi ji
    refine ⟨fun v => ⟨ji.ne.symm,?_⟩,?_⟩
    · rcases e.1 (sees_symm v) with q|q|q
      · exact False.elim (hb q)
      · exact Or.inl q
      · exact Or.inr ⟨q.2,q.1⟩
    · rintro ⟨_,q|q⟩
      · exact sees_symm (e.2 (Or.inr (Or.inl q)))
      · exact sees_symm (e.2 (Or.inr (Or.inr ⟨q.2,q.1⟩)))

private theorem degree_W_by_local (k : ℕ) {i : Fin (N k)} (wi : LeftW k i)
    (L : Finset (Fin (N k))) (hL : ∀ j∈L, LeftW k j) (hi : i∈L)
    (locDeg : ∀ j, LeftW k j → (Sees (roof k) i j ↔ j∈L ∧ j ≠ i)) :
    deg (roof k) i = L.card+1 := by
  classical
  let S := insert (A k) (insert (B k) L)
  have e : (Finset.univ.filter (Sees (roof k) i))=S.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,S,Finset.mem_insert]
    constructor
    · intro vis
      refine ⟨vis.1.symm, ?_⟩
      by_cases a : j=A k
      · exact Or.inl a
      by_cases b : j=B k
      · exact Or.inr (Or.inl b)
      by_cases bl : B k < j
      · exact False.elim (W_not_after_B k wi bl vis)
      have jv : j.val ≤ 2*k+3 := le_of_not_gt bl
      have j0 : j.val ≠ 0 := fun e => a (Fin.ext e)
      have jn : j.val ≠ 2*k+3 := fun e => b (Fin.ext e)
      have wj : LeftW k j := by constructor <;> omega
      exact Or.inr (Or.inr ((locDeg j wj).1 vis).1)
    · rintro ⟨ne,rfl|rfl|hj⟩
      · exact sees_symm (A_sees_W k wi)
      · exact sees_symm (B_sees_W k wi)
      · exact (locDeg j (hL j hj)).2 ⟨hj,ne⟩
  rw [deg_filter_card,e,Finset.card_erase_of_mem (by simp [S,hi])]
  have aL : A k ∉ L := fun a => by have ah := (hL _ a).1; exact (lt_irrefl 0) ah
  have bL : B k ∉ L := fun b => by have bh := (hL _ b).2; exact (lt_irrefl (2*k+3)) bh
  have ab : A k ≠ B k := fun e => by have f := congrArg Fin.val e; simp at f
  have aIL : A k ∉ insert (B k) L := by simp [ab,aL]
  simp only [S,Finset.card_insert_of_notMem aIL,Finset.card_insert_of_notMem bL]
  omega

theorem degree_W_left (k : ℕ) {i : Fin (N k)} (wi : LeftW k i) :
    deg (roof k) i = roof k i := by
  classical
  by_cases il : i.val ≤ k+1
  · let u : Fin (N k) := if i=U k then V k else U k
    have muv : u.val=k+1 ∨ u.val=k+2 := by dsimp [u]; split <;> simp
    let L := Finset.Icc (firstW k) u
    have hi : i∈L := by
      apply Finset.mem_Icc.mpr
      constructor
      · change 1 ≤ i.val; have := wi.1; omega
      · change i.val ≤ u.val; omega
    have hL (j : Fin (N k)) (hj : j∈L) : LeftW k j := by
      obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hj
      have lv : 1 ≤ j.val := lo
      have uv : j.val ≤ u.val := up
      constructor <;> omega
    have loc (j : Fin (N k)) (wj : LeftW k j) :
        Sees (roof k) i j ↔ j∈L ∧ j ≠ i := by
      rw [sees_W_first_iff k wi wj il]
      simp only [L,Finset.mem_Icc]
      have lo : firstW k ≤ j := by change 1 ≤ j.val; have := wj.1; omega
      constructor
      · rintro ⟨ne,h|⟨iu,jv⟩⟩
        · exact ⟨⟨lo, show j.val ≤ u.val by omega⟩,ne.symm⟩
        · have eu : u=V k := by simp [u,iu]
          exact ⟨⟨lo, by rw [eu,jv]⟩,ne.symm⟩
      · rintro ⟨⟨_,ju⟩,ne⟩
        refine ⟨ne.symm,?_⟩
        by_cases e : i=U k
        · have uv : u.val=k+2 := by simp [u,e]
          have jv : j.val ≤ u.val := ju
          by_cases jv' : j.val ≤ k+1
          · exact Or.inl jv'
          · exact Or.inr ⟨e,Fin.ext (by simp; omega)⟩
        · have uv : u.val=k+1 := by simp [u,e]
          have jv : j.val ≤ u.val := ju
          exact Or.inl (by omega)
    rw [degree_W_by_local k wi L hL hi loc,roof_W_left k i wi.1 wi.2]
    have card : L.card=u.val := by rw [show L=Finset.Icc (firstW k) u from rfl,Fin.card_Icc,val_firstW]; omega
    rw [card]
    by_cases e : i=U k
    · simp [u,e]
    · have niv : i.val ≠ k+1 := fun he => e (Fin.ext he)
      have niv' : i.val ≠ k+2 := by omega
      simp [u,e,niv,niv']
  · have ri : k+2 ≤ i.val := by omega
    let l : Fin (N k) := if i=V k then U k else V k
    have mlv : l.val=k+1 ∨ l.val=k+2 := by dsimp [l]; split <;> simp
    let L := Finset.Icc l (lastW k)
    have hi : i∈L := by
      apply Finset.mem_Icc.mpr
      constructor
      · change l.val ≤ i.val; omega
      · change i.val ≤ 2*k+2; have := wi.2; omega
    have hL (j : Fin (N k)) (hj : j∈L) : LeftW k j := by
      obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hj
      have lv : l.val ≤ j.val := lo
      have uv : j.val ≤ 2*k+2 := up
      constructor <;> omega
    have loc (j : Fin (N k)) (wj : LeftW k j) :
        Sees (roof k) i j ↔ j∈L ∧ j ≠ i := by
      rw [sees_W_last_iff k wi wj ri]
      simp only [L,Finset.mem_Icc]
      have up : j ≤ lastW k := by change j.val ≤ 2*k+2; have := wj.2; omega
      constructor
      · rintro ⟨ne,h|⟨iv,ju⟩⟩
        · exact ⟨⟨show l.val ≤ j.val by omega,up⟩,ne.symm⟩
        · have el : l=U k := by simp [l,iv]
          exact ⟨⟨by rw [el,ju],up⟩,ne.symm⟩
      · rintro ⟨⟨lj,_⟩,ne⟩
        refine ⟨ne.symm,?_⟩
        by_cases e : i=V k
        · have lv : l.val=k+1 := by simp [l,e]
          have jv : l.val ≤ j.val := lj
          by_cases jv' : k+2 ≤ j.val
          · exact Or.inl jv'
          · exact Or.inr ⟨e,Fin.ext (by simp; omega)⟩
        · have lv : l.val=k+2 := by simp [l,e]
          have jv : l.val ≤ j.val := lj
          exact Or.inl (by omega)
    rw [degree_W_by_local k wi L hL hi loc,roof_W_left k i wi.1 wi.2]
    rw [show L=Finset.Icc l (lastW k) from rfl,Fin.card_Icc,val_lastW]
    by_cases e : i=V k
    · simp [l,e]; omega
    · have niv : i.val ≠ k+2 := fun he => e (Fin.ext he)
      have niv' : i.val ≠ k+1 := by omega
      simp [l,e,niv,niv']; omega

theorem degree_W_right (k : ℕ) {i : Fin (N k)} (di : D k < i) (ie : i < E k) :
    deg (roof k) i = roof k i := by
  rw [←degree_reflect k i,degree_W_left k (refl_W di ie),roof_reflect]

theorem roof_core_nonterminal_exact (k : ℕ) (i : Fin (N k)) (ai : A k < i) (ie : i < E k) :
    deg (roof k) i = roof k i := by
  have av : 0 < i.val := ai
  have ev : i.val < 4*k+8 := ie
  rcases lt_trichotomy i (B k) with ib|rfl|bi
  · exact degree_W_left k ⟨ai,ib⟩
  · rw [degree_B,roof_B]
  · rcases lt_trichotomy i (D k) with di|rfl|di
    · have b : 2*k+3 < i.val := bi
      have d : i.val < 2*k+5 := di
      have e : i=C k := Fin.ext (by simp; omega)
      rw [e,degree_C,roof_C]
    · rw [degree_D,roof_D]
    · exact degree_W_right k di ie

end SkylineTwoTail
