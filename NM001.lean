import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! NM-001. A length-preserving equivalence between nonnegative Motzkin
walks and real lists satisfying the power identity at every prefix.
We use inverse step size for a compact intermediate-value argument. -/
noncomputable section
namespace NM001

def gap (q : ℕ) (u : ℝ) := (u+1)^q - u^q

lemma gap_mono (q : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    gap q u ≤ gap q v := by
  induction q with
  | zero => simp [gap]
  | succ q ih =>
    have h : ∀ t : ℝ, gap (q+1) t = t * gap q t + (t+1)^q := by
      intro t
      simp only [gap, pow_succ]
      ring
    rw [h, h]
    have hn : 0 ≤ gap q u := sub_nonneg.mpr (pow_le_pow_left₀ hu (by linarith) q)
    exact add_le_add (mul_le_mul hv ih hn (hu.trans hv))
      (pow_le_pow_left₀ (by linarith) (by linarith) q)

lemma gap_ge {q : ℕ} (hq : 0 < q) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ gap q u := by
  simpa [gap, zero_pow hq.ne'] using gap_mono q (le_refl (0:ℝ)) hu

def H (p q : ℕ) (s y : ℝ) := y^(p-q) * gap q (s*y)

variable {p q : ℕ}

lemma H_strict (hp : q < p) (hq : 0 < q) {s u v : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : u < v) : H p q s u < H p q s v := by
  have g : 0 < gap q (s*u) := lt_of_lt_of_le zero_lt_one (gap_ge hq (mul_nonneg hs hu))
  have a : u^(p-q) < v^(p-q) := pow_lt_pow_left₀ hv hu (Nat.sub_pos_of_lt hp).ne'
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right a g)
    (mul_le_mul_of_nonneg_left (gap_mono q (mul_nonneg hs hu)
      (mul_le_mul_of_nonneg_left hv.le hs)) (pow_nonneg (hu.trans hv.le) _))

lemma H_scale (hp : q < p) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    x^p * H p q s x⁻¹ = (s+x)^q - s^q := by
  have e : x^p * (x⁻¹)^(p-q) = x^q := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx.ne'), ← pow_add,
      Nat.add_sub_of_le hp.le]
  unfold H gap
  rw [← mul_assoc, e, mul_sub, ← mul_pow, ← mul_pow]
  have r : x * (s*x⁻¹) = s := by field_simp
  rw [mul_add, r, mul_one]

lemma root_exists (hp : q < p) (hq : 0 < q) {s : ℝ} (hs : 0 ≤ s) :
    ∃ x : ℝ, 0 < x ∧ H p q s x⁻¹ = 1 := by
  have hc : Continuous (H p q s) :=
    (continuous_id.pow _).mul
      ((((continuous_const.mul continuous_id).add continuous_const).pow _).sub
        ((continuous_const.mul continuous_id).pow _))
  have h0 : H p q s 0 = 0 := by simp [H, zero_pow (Nat.sub_pos_of_lt hp).ne']
  have h1 : 1 ≤ H p q s 1 := by simpa [H] using gap_ge hq hs
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (H p q s 0) (H p q s 1) from ⟨by rw [h0]; exact zero_le_one, h1⟩)
  have hy' : 0 < y := lt_of_le_of_ne hy.1 (by intro h; rw [← h, h0] at he; exact zero_ne_one he)
  exact ⟨y⁻¹, inv_pos.mpr hy', by rw [inv_inv, he]⟩

lemma roots_ordered (hp : q < p) (hq : 0 < q) {s t x y : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hx : 0 < x) (hy : 0 < y)
    (ex : H p q s x⁻¹ = 1) (ey : H p q t y⁻¹ = 1) : x ≤ y := by
  by_contra! h
  have i : x⁻¹ < y⁻¹ := (inv_lt_inv₀ hx hy).2 h
  have a := H_strict hp hq hs (inv_pos.mpr hx).le i
  have b : H p q s y⁻¹ ≤ H p q t y⁻¹ :=
    mul_le_mul_of_nonneg_left (gap_mono q (mul_nonneg hs (inv_pos.mpr hy).le)
      (mul_le_mul_of_nonneg_right hst (inv_pos.mpr hy).le))
      (pow_nonneg (inv_pos.mpr hy).le _)
  exact (ne_of_lt (a.trans_le b)) (ex.trans ey.symm)

def Edge (p q : ℕ) (s t : ℝ) : Prop := (t-s)^p = t^q - s^q

structure Ladder (p q : ℕ) where
  F : ℝ → ℝ
  above : ∀ s, 0 ≤ s → s < F s
  mono : ∀ s t, 0 ≤ s → s < t → F s < F t
  forward : ∀ s t, 0 ≤ s → s < t → (Edge p q s t ↔ t = F s)

def makeLadder (hp : q < p) (hq : 0 < q) : Ladder p q := by
  let d : ℝ → ℝ := fun s => Classical.choose (root_exists hp hq (le_max_left 0 s))
  have spec : ∀ s, 0 ≤ s → 0 < d s ∧ H p q s (d s)⁻¹ = 1 := by
    intro s hs
    have h := Classical.choose_spec (root_exists hp hq (le_max_left 0 s))
    change 0 < d s ∧ H p q (max 0 s) (d s)⁻¹ = 1 at h
    rwa [max_eq_right hs] at h
  refine ⟨fun s => s + d s, fun s hs => lt_add_of_pos_right _ (spec s hs).1, ?_, ?_⟩
  · intro s t hs hst
    have ht := hs.trans hst.le
    exact add_lt_add_of_lt_of_le hst (roots_ordered hp hq hs hst.le (spec s hs).1
      (spec t ht).1 (spec s hs).2 (spec t ht).2)
  · intro s t hs hst
    have hx : 0 < t-s := sub_pos.mpr hst
    have e := H_scale hp s hx
    rw [add_sub_cancel] at e
    obtain ⟨hd, he⟩ := spec s hs
    constructor
    · intro hed
      have ex : H p q s (t-s)⁻¹ = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero p hx.ne')
        rw [mul_one, e]
        exact hed.symm
      have a := roots_ordered hp hq hs le_rfl hx hd ex he
      have b := roots_ordered hp hq hs le_rfl hd hx he ex
      change t = s + d s; linarith
    · intro ht
      rw [ht]
      unfold Edge
      rw [add_sub_cancel_left]
      simpa only [he, mul_one] using H_scale hp s hd

lemma flip (ho : Odd p) {s t : ℝ} (e : Edge p q s t) : Edge p q t s := by
  unfold Edge at *
  rw [← neg_sub t s, ho.neg_pow, e, neg_sub]

namespace Ladder
variable (L : Ladder p q)

def U : ℕ → ℝ
  | 0 => 0
  | h+1 => L.F (U h)

lemma nonneg (h : ℕ) : 0 ≤ L.U h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (L.above _ ih).le

lemma increasing : StrictMono L.U :=
  strictMono_nat_of_lt_succ fun h => L.above _ (L.nonneg h)

lemma Finj {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : L.F s = L.F t) :
    s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim ((L.mono s t hs h).ne he)
  · exact h
  · exact False.elim ((L.mono t s ht h).ne he.symm)

def Adj (h k : ℕ) := k = h ∨ k = h+1 ∨ h = k+1

lemma step (ho : Odd p) (h : ℕ) {t : ℝ} (ht : 0 ≤ t) (e : Edge p q (L.U h) t) :
    ∃ k, Adj h k ∧ L.U k = t := by
  rcases lt_trichotomy (L.U h) t with a|a|a
  · exact ⟨h+1, Or.inr (Or.inl rfl), ((L.forward _ _ (L.nonneg h) a).mp e).symm⟩
  · exact ⟨h, Or.inl rfl, a⟩
  · cases h with
    | zero => exact False.elim (not_lt_of_ge ht a)
    | succ k =>
      have he := (L.forward _ _ ht a).mp (flip ho e)
      exact ⟨k, Or.inr (Or.inr rfl), L.Finj (L.nonneg k) ht he⟩

lemma up (h : ℕ) : Edge p q (L.U h) (L.U (h+1)) :=
  (L.forward _ _ (L.nonneg h) (L.above _ (L.nonneg h))).mpr rfl

lemma edge_of_adj (ho : Odd p) {h k : ℕ} (a : Adj h k) : Edge p q (L.U h) (L.U k) := by
  rcases a with rfl|rfl|rfl
  · simp [Edge, zero_pow ho.pos.ne']
  · exact L.up _
  · exact flip ho (L.up _)

/-- The list holds successive heights, excluding the starting height. -/
def Walk : ℕ → List ℕ → Prop
  | _, [] => True
  | h, k::ks => Adj h k ∧ Walk k ks

def encode : ℕ → List ℕ → List ℝ
  | _, [] => []
  | h, k::ks => (L.U k - L.U h)::encode k ks

lemma length_encode (h : ℕ) (ks : List ℕ) : (L.encode h ks).length = ks.length := by
  induction ks generalizing h with
  | nil => rfl
  | cons k ks ih => simp [encode, ih]

lemma injective (h : ℕ) : Function.Injective (L.encode h) := by
  intro u
  induction u generalizing h with
  | nil => intro v e; cases v <;> simp_all [encode]
  | cons k ks ih =>
    intro v e
    cases v with
    | nil => simp [encode] at e
    | cons j js =>
      simp only [encode, List.cons.injEq] at e
      have hj := L.increasing.injective (sub_left_inj.mp e.1)
      subst j
      exact congrArg (List.cons k) (ih k e.2)

/-- With starting state s, every prefix including the empty one is valid. -/
def Good (p q : ℕ) (s : ℝ) (xs : List ℝ) : Prop :=
  ∀ n : ℕ, 0 ≤ s + (xs.take n).sum ∧
    s^q + ((xs.take n).map (fun x => x^p)).sum = (s + (xs.take n).sum)^q

lemma good_cons {s x : ℝ} {xs : List ℝ} (hs : 0 ≤ s) :
    Good p q s (x::xs) ↔ Edge p q s (s+x) ∧ Good p q (s+x) xs := by
  have E : Edge p q s (s+x) ↔ s^q + x^p = (s+x)^q := by
    unfold Edge
    rw [add_sub_cancel_left]
    constructor <;> intro H' <;> linarith
  rw [E]
  constructor
  · intro a
    have e : s^q + x^p = (s+x)^q := by simpa using (a 1).2
    refine ⟨e, fun n => ?_⟩
    simpa only [List.take_succ_cons, List.sum_cons, List.map_cons, ← add_assoc, e] using a (n+1)
  · rintro ⟨e, a⟩ (_|n)
    · simpa using hs
    · simpa only [List.take_succ_cons, List.sum_cons, List.map_cons, ← add_assoc, e] using a n

lemma sound (ho : Odd p) (h : ℕ) (ks : List ℕ) (hw : Walk h ks) :
    Good p q (L.U h) (L.encode h ks) := by
  induction ks generalizing h with
  | nil => intro n; simpa [encode] using L.nonneg h
  | cons k ks ih =>
    rw [encode, good_cons (L.nonneg _), add_sub_cancel]
    exact ⟨L.edge_of_adj ho hw.1, ih k hw.2⟩

lemma complete (ho : Odd p) (h : ℕ) (xs : List ℝ) (hg : Good p q (L.U h) xs) :
    ∃ ks, Walk h ks ∧ L.encode h ks = xs := by
  induction xs generalizing h with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons x xs ih =>
    obtain ⟨e,tail⟩ := (good_cons (L.nonneg h)).mp hg
    have ht : 0 ≤ L.U h + x := by simpa using (tail 0).1
    obtain ⟨k,adj,he⟩ := L.step ho h ht e
    rw [← he] at tail
    obtain ⟨ks,w,hk⟩ := ih k tail
    exact ⟨k::ks, ⟨adj,w⟩, by rw [encode, he, add_sub_cancel_left, hk]⟩
end Ladder
open Ladder

def Solutions (p q n : ℕ) := {xs : List ℝ // xs.length = n ∧
  ∀ j : ℕ, 0 ≤ (xs.take j).sum ∧
    ((xs.take j).map (fun x => x^p)).sum = (xs.take j).sum^q}

def Paths (n : ℕ) := {ks : List ℕ // ks.length = n ∧ Walk 0 ks}

def motzkinEquiv (hp : q < p) (hq : 1 < q) (ho : Odd p) (n : ℕ) :
    Paths n ≃ Solutions p q n := by
  let L := makeLadder hp (by omega)
  have hg (xs : List ℝ) : Good p q (L.U 0) xs ↔
      ∀ j : ℕ, 0 ≤ (xs.take j).sum ∧
        ((xs.take j).map (fun x => x^p)).sum = (xs.take j).sum^q := by
    simp [Good, U, zero_pow (show q ≠ 0 by omega)]
  let f : Paths n → Solutions p q n := fun ks =>
    ⟨L.encode 0 ks.val, (L.length_encode _ _).trans ks.property.1,
     (hg _).mp (L.sound ho 0 _ ks.property.2)⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    exact Subtype.ext (L.injective 0 (congrArg Subtype.val e))
  · intro xs
    obtain ⟨ks,w,e⟩ := L.complete ho 0 xs.val ((hg _).mpr xs.property.2)
    have len : ks.length = n := by rw [← L.length_encode 0 ks, e, xs.property.1]
    exact ⟨⟨ks,len,w⟩, Subtype.ext e⟩

theorem universality (hp : q < p) (hq : 1 < q) (ho : Odd p) (n : ℕ) :
    Nonempty (Paths n ≃ Solutions p q n) := ⟨motzkinEquiv hp hq ho n⟩

#print axioms universality
#print axioms motzkinEquiv
end NM001

namespace NM001
open Ladder

/-- Count by number of remaining steps, then by starting height. -/
def count : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, 0 => count n 0 + count n 1
  | n+1, h+1 => count n h + (count n (h+1) + count n (h+2))

def W (n h : ℕ) := {ks : List ℕ // ks.length = n ∧ Walk h ks}

def addHead {n h k : ℕ} (a : Adj h k) (v : W n k) : W (n+1) h :=
  ⟨k::v.val, by simp [v.property.1], a, v.property.2⟩

def splitZero (n : ℕ) : W n 0 ⊕ W n 1 ≃ W (n+1) 0 := by
  let f : W n 0 ⊕ W n 1 → W (n+1) 0 :=
    Sum.elim (addHead (Or.inl rfl)) (addHead (Or.inr (Or.inl rfl)))
  apply Equiv.ofBijective f
  constructor
  · rintro (u|u) (v|v) e <;>
      have he := (List.cons.inj (congrArg Subtype.val e))
    all_goals first
      | exact congrArg Sum.inl (Subtype.ext he.2)
      | exact congrArg Sum.inr (Subtype.ext he.2)
      | exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext he.2))
      | exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext he.2))
      | have hne := he.1; omega
  · rintro ⟨(_|⟨k,ks⟩),hl,w⟩
    · simp at hl
    have hl' : ks.length = n := Nat.succ.inj hl
    have a : Adj 0 k := w.1
    rcases a with rfl|rfl|bad
    · exact ⟨Sum.inl ⟨ks,hl',w.2⟩, rfl⟩
    · exact ⟨Sum.inr ⟨ks,hl',w.2⟩, rfl⟩
    · omega

def splitPos (n h : ℕ) : W n h ⊕ (W n (h+1) ⊕ W n (h+2)) ≃ W (n+1) (h+1) := by
  let f : W n h ⊕ (W n (h+1) ⊕ W n (h+2)) → W (n+1) (h+1) :=
    Sum.elim (addHead (Or.inr (Or.inr rfl)))
      (Sum.elim (addHead (Or.inl rfl)) (addHead (Or.inr (Or.inl rfl))))
  apply Equiv.ofBijective f
  constructor
  · rintro (u|u|u) (v|v|v) e <;>
      have he := (List.cons.inj (congrArg Subtype.val e))
    all_goals first
      | exact congrArg Sum.inl (Subtype.ext he.2)
      | exact congrArg Sum.inr (Subtype.ext he.2)
      | exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext he.2))
      | exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext he.2))
      | have hne := he.1; omega
  · rintro ⟨(_|⟨k,ks⟩),hl,w⟩
    · simp at hl
    have hl' : ks.length = n := Nat.succ.inj hl
    have a : Adj (h+1) k := w.1
    rcases a with rfl|rfl|eq
    · exact ⟨Sum.inr (Sum.inl ⟨ks,hl',w.2⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨ks,hl',w.2⟩), rfl⟩
    · have : h = k := Nat.succ.inj eq
      subst k
      exact ⟨Sum.inl ⟨ks,hl',w.2⟩, rfl⟩

def ranked : (n h : ℕ) → W n h ≃ Fin (count n h)
  | 0, h =>
    { toFun := fun _ => ⟨0,by simp [count]⟩
      invFun := fun _ => ⟨[],rfl,trivial⟩
      left_inv := by
        intro x
        exact Subtype.ext (List.length_eq_zero_iff.mp x.property.1).symm
      right_inv := by
        intro x
        apply Fin.ext
        have h' := x.isLt
        simp only [count] at h'
        change 0 = x.val
        omega }
  | n+1, 0 => (splitZero n).symm.trans
      ((Equiv.sumCongr (ranked n 0) (ranked n 1)).trans finSumFinEquiv)
  | n+1, h+1 => (splitPos n h).symm.trans
      ((Equiv.sumCongr (ranked n h)
        ((Equiv.sumCongr (ranked n (h+1)) (ranked n (h+2))).trans finSumFinEquiv)).trans
        finSumFinEquiv)

theorem exact_count {p q : ℕ} (hp : q < p) (hq : 1 < q) (ho : Odd p) (n : ℕ) :
    Nonempty (Solutions p q n ≃ Fin (count n 0)) :=
  ⟨(motzkinEquiv hp hq ho n).symm.trans (ranked n 0)⟩

#print axioms exact_count
#eval (List.range 11).map fun n => count n 0
end NM001
