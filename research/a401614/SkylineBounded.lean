import SkylineCut

namespace SkylineCut
open OMA.S_oeis_a401614

def WeakGood {n : ℕ} (h : Fin n → ℕ) : Prop := ∀ i, deg h i ≤ h i

def topSites {n : ℕ} (M : ℕ) (h : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => h i = M)

@[simp] theorem mem_topSites {n M : ℕ} (h : Fin n → ℕ) (i : Fin n) :
    i ∈ topSites M h ↔ h i = M := by simp [topSites]

theorem weakGood_block {n a l : ℕ} (h : Fin n → ℕ) (hb : a+l ≤ n)
    (hg : WeakGood h) : WeakGood (block h hb) := by
  intro i
  rw [degIn_block h hb i]
  refine le_trans ?_ (hg (blockEmb hb i))
  unfold degIn deg
  exact Nat.card_le_card_of_injective (fun j => ⟨j.val,j.property.1⟩)
    (fun _ _ eq => Subtype.ext (congrArg (fun q : {j : Fin n // Sees h (blockEmb hb i) j} => q.val) eq))

theorem sees_of_topSites {n M : ℕ} {h : Fin n → ℕ}
    (hm : ∀ i, h i ≤ M) {i j : Fin n} (hi : h i = M) (hj : h j = M)
    (hij : i ≠ j) : Sees h i j := by
  have forward {u v : Fin n} (uv : u < v) (hu : h u = M) (hv : h v = M) :
      Sees h u v := by
    refine ⟨uv.ne, fun k hk => ?_⟩
    have hout : u < k ∧ k < v := by
      rcases hk with e | e
      · exact e
      · exact False.elim ((not_lt_of_ge uv.le) (e.1.trans e.2))
    have uk : (u : ℤ) < k := by exact_mod_cast hout.1
    have kv : (k : ℤ) < v := by exact_mod_cast hout.2
    rw [abs_of_nonneg (show 0 ≤ (v : ℤ)-u by omega),
      abs_of_nonneg (show 0 ≤ (v : ℤ)-k by omega),
      abs_of_nonneg (show 0 ≤ (k : ℤ)-u by omega), hu, hv]
    have hkM : (h k : ℤ) ≤ M := by exact_mod_cast hm k
    have b := mul_le_mul_of_nonneg_right hkM (show 0 ≤ (v : ℤ)-u by omega)
    nlinarith only [b]
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact forward h' hi hj
  · exact sees_symm (forward h' hj hi)

theorem topSites_card_le {n M : ℕ} (h : Fin n → ℕ)
    (hm : ∀ i, h i ≤ M) (hg : WeakGood h) :
    (topSites M h).card ≤ M+1 := by
  classical
  by_cases hT : (topSites M h).Nonempty
  · obtain ⟨i,hi⟩ := hT
    have hiM := (mem_topSites h i).1 hi
    have hs : (topSites M h).erase i ⊆ Finset.univ.filter (Sees h i) := by
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact sees_of_topSites hm hiM ((mem_topSites h j).1 hj) hne.symm
    have cardle := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hi] at cardle
    have dg : (Finset.univ.filter (Sees h i)).card = deg h i := by
      unfold deg
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [dg] at cardle
    have hmax : deg h i ≤ M := (hg i).trans hiM.le
    omega
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.zero_le]

def skylineBound : ℕ → ℕ
  | 0 => 1
  | m+1 => (m+3) * skylineBound m + (m+2)

theorem skylineBound_factorial (m : ℕ) : skylineBound m + 1 = (m+2).factorial := by
  induction m with
  | zero => decide
  | succ m ih =>
    change (m+3) * skylineBound m + (m+2) + 1 = (m+2+1).factorial
    calc
      _ = (m+3) * (skylineBound m + 1) := by ring
      _ = _ := by rw [ih, Nat.factorial_succ (m+2)]

/-- Split at the first highest site and count the shorter remaining top list. -/
private theorem suffix_top_card {n M : ℕ} (h : Fin n → ℕ) (i : Fin n)
    (hi : i ∈ topSites M h) (hmin : ∀ j ∈ topSites M h, i ≤ j) :
    let a := i.val+1
    let l := n-a
    let hb : a+l ≤ n := by have := i.isLt; omega
    (topSites M (block h hb)).card = ((topSites M h).erase i).card := by
  classical
  intro a l hb
  let f := blockEmb hb
  have hf : Function.Injective f := blockEmb_inj hb
  let emb : Fin l ↪ Fin n := ⟨f,hf⟩
  have heq : (topSites M (block h hb)).map emb = (topSites M h).erase i := by
    ext j
    simp only [Finset.mem_map, Finset.mem_erase, mem_topSites]
    constructor
    · rintro ⟨k,hk,rfl⟩
      refine ⟨?_,hk⟩
      intro e
      have e' := congrArg Fin.val e
      change a+k.val = i.val at e'
      dsimp [a] at e'
      omega
    · rintro ⟨hn,hj⟩
      have hle : i ≤ j := hmin j ((mem_topSites h j).2 hj)
      have hlt : i < j := lt_of_le_of_ne hle hn.symm
      have hv : i.val < j.val := hlt
      let k : Fin l := ⟨j.val-a, by dsimp [l,a]; have := j.isLt; omega⟩
      have he : emb k = j := Fin.ext (by
        change a + (j.val-a) = j.val
        dsimp [a]
        omega)
      refine ⟨k,?_,he⟩
      change h (emb k) = M
      rwa [he]
  rw [← heq, Finset.card_map]

private theorem length_bound_by_top_count (m B : ℕ)
    (smaller : ∀ n (h : Fin n → ℕ), (∀ i, h i ≤ m) → WeakGood h → n ≤ B) :
    ∀ k n (h : Fin n → ℕ), (∀ i, h i ≤ m+1) →
      WeakGood h → (topSites (m+1) h).card = k →
      n ≤ (k+1)*B+k := by
  intro k
  induction k with
  | zero =>
    intro n h hm hg hk
    have hb (i : Fin n) : h i ≤ m := by
      have no : h i ≠ m+1 := by
        intro e
        have hmem : i ∈ topSites (m+1) h := (mem_topSites h i).2 e
        rw [Finset.card_eq_zero.mp hk] at hmem
        exact False.elim (Finset.notMem_empty i hmem)
      have := hm i
      omega
    simpa using smaller n h hb hg
  | succ k ih =>
    intro n h hm hg hk
    let T := topSites (m+1) h
    have hT : T.Nonempty := Finset.card_pos.mp (by change 0 < (topSites (m+1) h).card; omega)
    let i := T.min' hT
    have hi : i ∈ T := Finset.min'_mem T hT
    have hmin : ∀ j ∈ T, i ≤ j := fun j hj => Finset.min'_le T j hj
    let a := i.val+1
    let l := n-a
    let hl : 0+i.val ≤ n := by have := i.isLt; omega
    let hr : a+l ≤ n := by have := i.isLt; omega
    let left := block h hl
    let right := block h hr
    have hL (k : Fin i.val) : left k ≤ m := by
      have hlt : blockEmb hl k < i := by
        change 0+k.val < i.val
        simpa using k.isLt
      have hbound := hm (blockEmb hl k)
      have ne : left k ≠ m+1 := by
        intro he
        have htop : blockEmb hl k ∈ T := (mem_topSites h _).2 he
        exact (not_lt_of_ge (hmin _ htop)) hlt
      change left k ≤ m+1 at hbound
      omega
    have hR (k : Fin l) : right k ≤ m+1 := hm (blockEmb hr k)
    have hgl : WeakGood left := weakGood_block h hl hg
    have hgr : WeakGood right := weakGood_block h hr hg
    have hl' : i.val ≤ B := smaller _ left hL hgl
    have hrCount : (topSites (m+1) right).card = k := by
      have eq := suffix_top_card h i hi hmin
      change (topSites (m+1) right).card = (T.erase i).card at eq
      rw [eq, Finset.card_erase_of_mem hi]
      change T.card = k+1 at hk
      omega
    have hr' := ih _ right hR hgr hrCount
    have split : n = i.val + 1 + l := by
      dsimp [l,a]; have := i.isLt; omega
    calc
      n ≤ B + 1 + ((k+1)*B+k) := by omega
      _ = ((k+1)+1)*B+(k+1) := by ring

/-- The length of a bounded-height skyline whose degrees do not exceed its roofs. -/
theorem bounded_skyline_length (M : ℕ) :
    ∀ n (h : Fin n → ℕ), (∀ i, h i ≤ M) → WeakGood h → n ≤ skylineBound M := by
  induction M with
  | zero =>
    intro n h hm hg
    have htop : topSites 0 h = Finset.univ := by
      ext i
      simp only [mem_topSites,Finset.mem_univ,iff_true]
      have := hm i
      omega
    have hbound := topSites_card_le h hm hg
    simpa [htop, skylineBound] using hbound
  | succ m ih =>
    intro n h hm hg
    let k := (topSites (m+1) h).card
    let B := skylineBound m
    have hk : k ≤ m+2 := topSites_card_le h hm hg
    have hn : n ≤ (k+1)*B+k := length_bound_by_top_count m B ih k n h hm hg rfl
    change n ≤ (m+3)*B+(m+2)
    exact hn.trans (Nat.add_le_add (Nat.mul_le_mul_right B (by omega)) hk)

end SkylineCut
