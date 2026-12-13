import SkylineMaxGap

namespace SkylineCut
open OMA.S_oeis_a401614

def twoPeak {a b : ℕ} (i : Fin (2*a+b+2)) : ℕ :=
  if i.val < a then a
  else if i.val = a then a+b+1
  else if i.val < a+b+1 then b+1
  else if i.val = a+b+1 then a+b+1
  else a

private theorem flat_band_visible {n : ℕ} (h : Fin n → ℕ) (lo hi : Fin n)
    (level : ℕ) (hmin : ∀ i, lo ≤ i → i ≤ hi → level ≤ h i)
    (flat : ∀ i, lo < i → i < hi → h i = level)
    {i j : Fin n} (il : lo ≤ i) (ih : i ≤ hi) (jl : lo ≤ j) (jh : j ≤ hi)
    (ne : i ≠ j) : Sees h i j := by
  have forward {u v : Fin n} (ul : lo ≤ u) (uh : u ≤ hi)
      (vl : lo ≤ v) (vh : v ≤ hi) (uv : u < v) : Sees h u v := by
    refine ⟨uv.ne,fun k hk => ?_⟩
    have w : u < k ∧ k < v := hk.resolve_right
      (fun z => (not_lt_of_ge uv.le) (z.1.trans z.2))
    have hu : (u : ℤ) < k := by exact_mod_cast w.1
    have hv : (k : ℤ) < v := by exact_mod_cast w.2
    rw [abs_of_nonneg (show 0 ≤ (v : ℤ)-u by omega),
      abs_of_nonneg (show 0 ≤ (v : ℤ)-k by omega),
      abs_of_nonneg (show 0 ≤ (k : ℤ)-u by omega),
      flat k (ul.trans_lt w.1) (w.2.trans_le vh)]
    calc
      _ = (level : ℤ)*((v : ℤ)-k) + (level : ℤ)*((k : ℤ)-u) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hmin u ul uh) (by omega))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hmin v vl vh) (by omega))
  rcases lt_or_gt_of_ne ne with e|e
  · exact forward il ih jl jh e
  · exact sees_symm (forward jl jh il ih e)

private theorem degree_from_set {n : ℕ} (h : Fin n → ℕ) (i : Fin n) (S : Finset (Fin n))
    (hi : i ∈ S) (vis : ∀ j, Sees h i j ↔ j ∈ S ∧ j ≠ i) :
    deg h i = S.card - 1 := by
  classical
  have e : (Finset.univ.filter (Sees h i)) = S.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase, vis, and_comm]
  rw [deg_filter_card,e,Finset.card_erase_of_mem hi]

theorem twoPeak_valid (a b : ℕ) (ha : 1 ≤ a) :
    Valid (@twoPeak a b) := by
  let N := 2*a+b+2
  let H := a+b+1
  let p : Fin N := ⟨a,by dsimp [N]; omega⟩
  let q : Fin N := ⟨a+b+1,by dsimp [N]; omega⟩
  let z : Fin N := ⟨0,by dsimp [N]; omega⟩
  let e : Fin N := ⟨N-1,by dsimp [N]; omega⟩
  let h : Fin N → ℕ := twoPeak
  have lev (i : Fin N) : h i = if i < p then a else if i = p then H
      else if i < q then b+1 else if i = q then H else a := by
    have ep : i.val = a ↔ i = p := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
    have eq : i.val = a+b+1 ↔ i = q := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
    change twoPeak i = _
    simp only [twoPeak,ep,eq] <;> rfl
  have pq : p < q := by change a < a+b+1; omega
  have floorH : a < H ∧ b+1 < H := by dsimp [H]; omega
  have hp : h p = H := by rw [lev]; simp
  have hq : h q = H := by rw [lev]; simp [pq.ne.symm,not_lt_of_ge pq.le]
  have left (i : Fin N) (ip : i < p) : h i = a := by rw [lev]; simp [ip]
  have mid (i : Fin N) (pi : p < i) (iq : i < q) : h i = b+1 := by
    rw [lev]; simp [not_lt_of_ge pi.le,pi.ne.symm,iq]
  have right (i : Fin N) (qi : q < i) : h i = a := by
    have pi := pq.trans qi
    rw [lev]; simp [not_lt_of_ge pi.le,pi.ne.symm,not_lt_of_ge qi.le,qi.ne.symm]
  have hm (i : Fin N) : h i ≤ H := by
    rcases lt_trichotomy i p with w|rfl|w
    · rw [left i w]; exact floorH.1.le
    · rw [hp]
    · rcases lt_trichotomy i q with v|rfl|v
      · rw [mid i w v]; exact floorH.2.le
      · rw [hq]
      · rw [right i v]; exact floorH.1.le
  have zl (i : Fin N) : z ≤ i := Nat.zero_le i.val
  have er (i : Fin N) : i ≤ e := by
    change i.val ≤ N-1
    have := i.isLt; omega
  have vL (i j : Fin N) (ip : i ≤ p) (jp : j ≤ p) (ne : i ≠ j) : Sees h i j := by
    refine flat_band_visible h z p a ?_ (fun k _ kp => left k kp) (zl i) ip (zl j) jp ne
    intro k _ kp
    rcases lt_or_eq_of_le kp with l|rfl
    · rw [left k l]
    · rw [hp]; exact floorH.1.le
  have vM (i j : Fin N) (pi : p ≤ i) (iq : i ≤ q) (pj : p ≤ j) (jq : j ≤ q)
      (ne : i ≠ j) : Sees h i j := by
    refine flat_band_visible h p q (b+1) ?_ mid pi iq pj jq ne
    intro k pk kq
    rcases lt_or_eq_of_le pk with l|rfl
    · rcases lt_or_eq_of_le kq with r|rfl
      · rw [mid k l r]
      · rw [hq]; exact floorH.2.le
    · rw [hp]; exact floorH.2.le
  have vR (i j : Fin N) (qi : q ≤ i) (qj : q ≤ j) (ne : i ≠ j) : Sees h i j := by
    refine flat_band_visible h q e a ?_ (fun k qk _ => right k qk) qi (er i) qj (er j) ne
    intro k qk _
    rcases lt_or_eq_of_le qk with r|rfl
    · rw [right k r]
    · rw [hq]; exact floorH.1.le
  intro i
  change deg h i = h i
  rcases lt_trichotomy i p with ip|rfl|pi
  · have eq := degree_from_set h i (Finset.Iic p) (Finset.mem_Iic.2 ip.le) (by
      intro j
      simp only [Finset.mem_Iic]
      refine ⟨fun v => ⟨le_of_not_gt (fun pj => blocked_by_maximum hm hp ip pj
        (Or.inl (by rw [left i ip]; exact floorH.1)) v),v.1.symm⟩,
        fun ⟨jp,ne⟩ => vL i j ip.le jp ne.symm⟩)
    rw [eq,Fin.card_Iic,left i ip]
    change a+1-1=a
    omega
  · have eq := degree_from_set h p (Finset.Iic q) (Finset.mem_Iic.2 pq.le) (by
      intro j
      simp only [Finset.mem_Iic]
      refine ⟨fun v => ⟨le_of_not_gt (fun qj => blocked_by_maximum hm hq pq qj
        (Or.inr (by rw [right j qj]; exact floorH.1)) v),v.1.symm⟩,?_⟩
      rintro ⟨jq,ne⟩
      rcases le_total j p with jp|pj
      · exact vL p j le_rfl jp ne.symm
      · exact vM p j le_rfl pq.le pj jq ne.symm)
    rw [eq,Fin.card_Iic,hp]
    change (a+b+1)+1-1=a+b+1
    omega
  · rcases lt_trichotomy i q with iq|rfl|qi
    · have eq := degree_from_set h i (Finset.Icc p q) (Finset.mem_Icc.2 ⟨pi.le,iq.le⟩) (by
        intro j
        simp only [Finset.mem_Icc]
        have low : h i < H := by rw [mid i pi iq]; exact floorH.2
        refine ⟨fun v => ⟨⟨le_of_not_gt (fun jp => blocked_by_maximum hm hp jp pi
          (Or.inr low) (sees_symm v)),le_of_not_gt (fun qj => blocked_by_maximum hm hq iq qj
          (Or.inl low) v)⟩,v.1.symm⟩,?_⟩
        rintro ⟨⟨pj,jq⟩,ne⟩
        exact vM i j pi.le iq.le pj jq ne.symm)
      rw [eq,Fin.card_Icc,mid i pi iq]
      change (a+b+1)+1-a-1=b+1
      omega
    · have eq := degree_from_set h q (Finset.Ici p) (Finset.mem_Ici.2 pq.le) (by
        intro j
        simp only [Finset.mem_Ici]
        refine ⟨fun v => ⟨le_of_not_gt (fun jp => blocked_by_maximum hm hp jp pq
          (Or.inl (by rw [left j jp]; exact floorH.1)) (sees_symm v)),v.1.symm⟩,?_⟩
        rintro ⟨pj,ne⟩
        rcases le_total j q with jq|qj
        · exact vM q j pq.le le_rfl pj jq ne.symm
        · exact vR q j le_rfl qj ne.symm)
      rw [eq,Fin.card_Ici,hq]
      change (2*a+b+2)-a-1=a+b+1
      omega
    · have eq := degree_from_set h i (Finset.Ici q) (Finset.mem_Ici.2 qi.le) (by
        intro j
        simp only [Finset.mem_Ici]
        refine ⟨fun v => ⟨le_of_not_gt (fun jq => blocked_by_maximum hm hq jq qi
          (Or.inr (by rw [right i qi]; exact floorH.1)) (sees_symm v)),v.1.symm⟩,
         fun ⟨qj,ne⟩ => vR i j qi.le qj ne.symm⟩)
      rw [eq,Fin.card_Ici,right i qi]
      change (2*a+b+2)-(a+b+1)-1=a
      omega

theorem twoPeak_cost (a b : ℕ) :
    (∑ i, @twoPeak a b i) = 2*a*a + b*(b+1) + 2*(a+b+1) := by
  classical
  let N := 2*a+b+2
  let H := a+b+1
  let p : Fin N := ⟨a,by dsimp [N]; omega⟩
  let q : Fin N := ⟨a+b+1,by dsimp [N]; omega⟩
  have pq : p < q := by change a < a+b+1; omega
  let L := Finset.Iio p
  let M := Finset.Ioo p q
  let R := Finset.Ioi q
  have split (i : Fin N) : twoPeak i =
      (if i ∈ L then a else 0) + (if i = p then H else 0) +
      (if i ∈ M then b+1 else 0) + (if i = q then H else 0) +
      (if i ∈ R then a else 0) := by
    have e₁ : i.val < a ↔ i < p := Iff.rfl
    have e₂ : i.val = a ↔ i = p := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
    have e₃ : i.val < a+b+1 ↔ i < q := Iff.rfl
    have e₄ : i.val = a+b+1 ↔ i = q := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
    simp only [twoPeak,e₁,e₂,e₃,e₄,L,M,R,Finset.mem_Iio,Finset.mem_Ioo,Finset.mem_Ioi]
    rcases lt_trichotomy i p with ip|rfl|pi
    · have iq := ip.trans pq
      simp [ip,ip.ne,iq,iq.ne,not_lt_of_ge ip.le,not_lt_of_ge iq.le]
    · simp [pq,pq.ne,not_lt_of_ge pq.le,H]
    · rcases lt_trichotomy i q with iq|rfl|qi
      · simp [not_lt_of_ge pi.le,pi.ne.symm,iq,iq.ne,pi,not_lt_of_ge iq.le]
      · simp [pq,not_lt_of_ge pq.le,pq.ne.symm,H]
      · have pi' := pq.trans qi
        simp [not_lt_of_ge pi'.le,pi'.ne.symm,not_lt_of_ge qi.le,qi.ne.symm,qi]
  have A : (∑ i : Fin N, if i ∈ L then a else 0) = a*a := by
    rw [← Finset.sum_filter]
    have lc : L.card = a := by rw [show L = Finset.Iio p from rfl,Fin.card_Iio]
    simp [lc]
  have B : (∑ i : Fin N, if i ∈ M then b+1 else 0) = b*(b+1) := by
    rw [← Finset.sum_filter]
    have mc : M.card = b := by simp [M,Fin.card_Ioo,p,q]; omega
    simp [mc]
  have C : (∑ i : Fin N, if i ∈ R then a else 0) = a*a := by
    rw [← Finset.sum_filter]
    have rc : R.card = a := by
      simp only [R,Fin.card_Ioi]
      change (2*a+b+2)-1-(a+b+1)=a
      omega
    simp [rc]
  change (∑ i : Fin N, @twoPeak a b i) = _
  simp_rw [split]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [A,B,C]
  dsimp [H]
  ring

/-- For every n≥5 the two-maximum family gives the explicit quadratic comparison. -/
theorem comparison_quadratic (n : ℕ) (hn : 5 ≤ n) :
    ∃ h : Fin n → ℕ, Valid h ∧ 3 * (∑ i, h i) ≤ n*n+n+16 := by
  have decomposition : ∃ a r : ℕ, 1 ≤ a ∧ r < 3 ∧ n = 2*a+(a+r)+2 := by
    refine ⟨(n-2)/3,(n-2)%3,?_,?_,?_⟩ <;> omega
  obtain ⟨a,r,ha,hr,rfl⟩ := decomposition
  refine ⟨twoPeak,twoPeak_valid a (a+r) ha,?_⟩
  rw [twoPeak_cost]
  have h : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases h with rfl|rfl|rfl <;> nlinarith only

end SkylineCut
