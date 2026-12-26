import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Frontend

set_option maxHeartbeats 3000000
set_option maxRecDepth 2400

/-!
# Rook mobility on a rectangle

A board is indexed from zero. Only the initial m rows and n columns matter.
A directed move is counted at its destination. There is a unique legal
source exactly when the destination is empty and some earlier square is
occupied. The equivalence is proved below.
-/
namespace Rook

abbrev Row := ℕ → Bool
abbrev Board := ℕ → Row

def tot : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => tot n f + f n

theorem start (n : ℕ) (f : ℕ → ℕ) :
    tot (n+1) f = f 0 + tot n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot, ih, tot.eq_2]; omega

theorem join (m n : ℕ) (f : ℕ → ℕ) :
    tot (m+n) f = tot m f + tot n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [show m + n.succ = (m+n)+1 by omega, tot, ih, tot.eq_2]; omega

theorem extTot {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : tot n f = tot n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tot]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem plus (n : ℕ) (f g : ℕ → ℕ) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot]; omega

theorem times (n k : ℕ) (f : ℕ → ℕ) :
    tot n (fun i => k * f i) = k * tot n f := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp only [tot]; rw [ih, Nat.mul_add]

theorem flat (n k : ℕ) : tot n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp only [tot, ih, Nat.succ_mul]

theorem exchange (m n : ℕ) (f : ℕ → ℕ → ℕ) :
    tot m (fun i => tot n (f i)) = tot n (fun j => tot m (fun i => f i j)) := by
  induction m with
  | zero => simp [tot, flat]
  | succ m ih => simp only [tot]; rw [plus n, ih]

def flipI (n i : ℕ) := n-1-i
def rev (n : ℕ) (f : Row) : Row := fun i => f (flipI n i)

theorem backwards (n : ℕ) (f : ℕ → ℕ) :
    tot n (fun i => f (flipI n i)) = tot n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start, show flipI (n+1) 0 = n by unfold flipI; omega]
    have h : (fun i => f (flipI (n+1) (i+1))) = fun i => f (flipI n i) := by
      funext i; congr 1; unfold flipI; omega
    rw [h, ih]
    change _ = tot n f + f n
    omega

def seen : ℕ → Row → Bool
  | 0, _ => false
  | n+1, f => seen n f || f n

def legal (f : Row) (i j : ℕ) : Prop :=
  i < j ∧ f i = true ∧ f j = false ∧ ∀ k, i < k → k < j → f k = false

theorem seen_iff (n : ℕ) (f : Row) : seen n f = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    simp only [seen, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,h,e⟩|e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, e⟩
    · rintro ⟨i,h,e⟩
      by_cases a : i=n
      · exact Or.inr (a ▸ e)
      · exact Or.inl ⟨i, by omega, e⟩

theorem last_seen {n : ℕ} {f : Row} (h : seen n f = true) :
    ∃ i < n, f i = true ∧ ∀ k, i < k → k < n → f k = false := by
  induction n with
  | zero => simp [seen] at h
  | succ n ih =>
    cases a : f n with
    | true => exact ⟨n,by omega,a,fun k hk hl => by omega⟩
    | false =>
      obtain ⟨i,hi,e,H⟩ := ih (by simpa [seen,a] using h)
      refine ⟨i,by omega,e,fun k hk hl => ?_⟩
      by_cases b : k=n
      · exact b ▸ a
      · exact H k hk (by omega)

def incoming (f : Row) (j : ℕ) : ℕ := if seen j f && !f j then 1 else 0

theorem legal_iff (f : Row) (j : ℕ) :
    incoming f j = 1 ↔ ∃! i, legal f i j := by
  simp only [incoming, ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨i,hi,e,H⟩ := last_seen a
    refine ⟨i,⟨hi,e,b,H⟩,?_⟩
    rintro k ⟨hk,g,_,G⟩
    rcases lt_trichotomy k i with l|l|l
    · have := G i l hi; simp_all
    · exact l
    · have := H k l hk; simp_all
  · rintro ⟨i,⟨hi,e,b,_⟩,_⟩
    exact ⟨(seen_iff _ _).mpr ⟨i,hi,e⟩,b⟩

def bit (b : Bool) : ℕ := if b then 1 else 0
def gap (n : ℕ) (f : Row) := tot n (fun i => bit (!seen (i+1) f))
def occ (n : ℕ) (f : Row) := tot n (fun i => bit (f i))
def ray (n : ℕ) (f : Row) := tot n (incoming f)
def along (n : ℕ) (f : Row) := ray n f + ray n (rev n f)
def gaps (n : ℕ) (f : Row) := gap n f + gap n (rev n f)

theorem ray_id (n : ℕ) (f : Row) : ray n f + occ n f + gap n f = n := by
  unfold ray occ gap
  rw [← plus, ← plus]
  have e : ∀ i : ℕ, incoming f i + bit (f i) + bit (!seen (i+1) f) = 1 := by
    intro i
    cases a : seen i f <;> cases b : f i <;> simp [incoming, bit, seen,a,b]
  simp only [e, flat, Nat.mul_one]

theorem along_id (n : ℕ) (f : Row) : along n f + 2*occ n f + gaps n f = 2*n := by
  have h := ray_id n (rev n f)
  have b : occ n (rev n f) = occ n f := backwards n (fun i => bit (f i))
  rw [b] at h
  have := ray_id n f
  unfold along gaps
  omega

end Rook

namespace Rook

theorem reach (n : ℕ) (f : Row) :
    (gap n f = n ∧ seen n f = false) ∨
    (gap n f < n ∧ seen n f = true ∧ f (gap n f) = true) := by
  induction n with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    have eq : gap (n+1) f = gap n f + bit (!seen (n+1) f) := rfl
    rw [eq]
    rcases ih with ⟨h,s⟩|⟨h,s,a⟩
    · cases b : f n <;> simp [h,seen,s,b,bit]
    · right; simp [seen,s,bit,a,Nat.lt_succ_of_lt h]

def debit (t i : ℕ) := t - 2*i
def pay (n t : ℕ) (f : Row) := tot n (fun i => bit (f i) * debit t i)

theorem term_le {n i : ℕ} (f : ℕ → ℕ) (hi : i<n) : f i ≤ tot n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tot]
    by_cases h : i=n
    · subst i; omega
    · have := ih (by omega); omega

theorem ray_bound (n t : ℕ) (f : Row) (ht : t ≤ 2*n) :
    t ≤ 2*gap n f + pay n t f := by
  rcases reach n f with ⟨h,_⟩|⟨h,_,a⟩
  · omega
  · have k := term_le (fun i => bit (f i) * debit t i) h
    simp only [a,bit,ite_true,Nat.one_mul,debit] at k
    unfold pay debit bit
    omega

def tax (n t i : ℕ) := debit t i + debit t (flipI n i)
def paid (n t : ℕ) (f : Row) := tot n (fun i => bit (f i) * tax n t i)
def due (n t : ℕ) (f : Row) := 2*gaps n f + paid n t f

theorem due_eq (n t : ℕ) (f : Row) : due n t f =
    (2 * gap n f + pay n t f) + (2 * gap n (rev n f) + pay n t (rev n f)) := by
  have h : pay n t (rev n f) = tot n (fun i => bit (f i) * debit t (flipI n i)) := by
    unfold pay
    rw [← backwards n (fun i => bit (f i) * debit t (flipI n i))]
    apply extTot; intro i hi
    rw [show flipI n (flipI n i) = i by unfold flipI; omega]
    rfl
  rw [h]
  unfold due gaps paid pay tax
  simp only [Nat.mul_add, plus]
  omega

/-- The comparison is an equality when checking the attaining board. -/
def cmp (exactly : Bool) (a b : ℕ) : Prop := a ≤ b ∧ (exactly = true → a = b)

theorem cmpAdd {e : Bool} {a b c d : ℕ} (h : cmp e a b) (g : cmp e c d) :
    cmp e (a+c) (b+d) :=
  ⟨Nat.add_le_add h.1 g.1, fun w => by rw [h.2 w,g.2 w]⟩

theorem cmpSum {e : Bool} {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, cmp e (f i) (g i)) :
    cmp e (tot n f) (tot n g) := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ => rfl⟩
  | succ n ih => exact cmpAdd (ih (fun i hi => h i (by omega))) (h n (by omega))

def tr (B : Board) : Board := fun j i => B i j
def moves (m n : ℕ) (B : Board) :=
  tot m (fun i => along n (B i)) + tot n (fun j => along m (tr B j))
def count (m n : ℕ) (B : Board) := tot m (fun i => occ n (B i))
def miss (m n : ℕ) (B : Board) := tot m (fun i => gaps n (B i))
def cash (m n : ℕ) (R : ℕ → ℕ) (B : Board) := tot m (fun i => paid n (R i) (B i))

theorem tally (m n : ℕ) (B : Board) :
    tot m (fun i => along n (B i)) + 2*count m n B + miss m n B = 2*(m*n) := by
  unfold count miss
  rw [← times, ← plus, ← plus]
  simp only [along_id, flat]
  ring

theorem total_moves (m n : ℕ) (B : Board) :
    moves m n B + 4*count m n B + miss m n B + miss n m (tr B) = 4*(m*n) := by
  have e : count m n B = count n m (tr B) := exchange m n (fun i j => bit (B i j))
  have a := tally m n B
  have b := tally n m (tr B)
  rw [Nat.mul_comm n m] at b
  unfold moves
  omega

theorem ray_sum {m n : ℕ} {R : ℕ → ℕ} {B : Board} {e : Bool}
    (h : ∀ i < m, cmp e (2*R i) (due n (R i) (B i))) :
    cmp e (2*tot m R) (2*miss m n B + cash m n R B) := by
  have k := cmpSum (f := fun i => 2*R i) (g := fun i => due n (R i) (B i)) h
  unfold due at k
  rw [times, plus, times] at k
  exact k

theorem cell_sum {m n : ℕ} {R C : ℕ → ℕ} {B : Board} {e : Bool}
    (h : ∀ i < m, ∀ j < n, cmp e (bit (B i j) * (tax n (R i) j + tax m (C j) i))
      (8*bit (B i j))) :
    cmp e (cash m n R B + cash n m C (tr B)) (8*count m n B) := by
  unfold cash count paid occ tr
  rw [exchange n m (fun j i => bit (B i j) * tax m (C j) i), ← plus, ← times]
  apply cmpSum; intro i hi
  rw [← plus, ← times]
  apply cmpSum; intro j hj
  rw [← Nat.mul_add]
  exact h i hi j hj

theorem combine {m n : ℕ} {R C : ℕ → ℕ} {B : Board} {e : Bool}
    (rows : ∀ i < m, cmp e (2*R i) (due n (R i) (B i)))
    (cols : ∀ j < n, cmp e (2*C j) (due m (C j) (tr B j)))
    (cells : ∀ i < m, ∀ j < n, cmp e (bit (B i j) * (tax n (R i) j + tax m (C j) i))
      (8*bit (B i j))) :
    cmp e (moves m n B + tot m R + tot n C) (4*(m*n)) := by
  obtain ⟨hr,er⟩ := ray_sum rows
  obtain ⟨hc,ec⟩ := ray_sum cols
  obtain ⟨hp,ep⟩ := cell_sum cells
  have ht := total_moves m n B
  constructor
  · omega
  · intro a; specialize er a; specialize ec a; specialize ep a; omega

end Rook

namespace Rook

/-- The line certificate uses at most four cells at either end. -/
def endOK (n t : ℕ) (f : Row) : Bool :=
  let k := min n 4
  decide (gap k f < 4) && (2 * gap k f + pay k t f == t)

def fit (n t : ℕ) (f : Row) : Bool :=
  decide (t ≤ 8) && decide (t ≤ 2*n) && endOK n t f && endOK n t (rev n f)

theorem seen_eq {n : ℕ} {f g : Row} (h : ∀ i < n, f i = g i) : seen n f = seen n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seen]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem endOK_eq {n m t : ℕ} {f g : Row} (len : min n 4 = min m 4)
    (h : ∀ i < min n 4, f i = g i) : endOK n t f = endOK m t g := by
  have e : gap (min n 4) f = gap (min n 4) g := by
    apply extTot; intro i hi
    rw [seen_eq (n := i+1) (g := g) (fun j hj => h j (by omega))]
  have p : pay (min n 4) t f = pay (min n 4) t g := by
    apply extTot; intro i hi; rw [h i hi]
  unfold endOK; dsimp only
  rw [← len,e,p]

theorem ray_tight (n t : ℕ) (f : Row) (ht : t ≤ 8) (h : endOK n t f = true) :
    2*gap n f + pay n t f = t := by
  simp only [endOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  induction n with
  | zero => exact h.2
  | succ n ih =>
    by_cases hn : n < 4
    · rw [min_eq_left (show n+1 ≤ 4 by omega)] at h; exact h.2
    have he : min (n+1) 4 = min n 4 := by omega
    rw [he] at h
    specialize ih h
    have a : gap 4 f < 4 := by simpa only [min_eq_right (show 4 ≤ n by omega)] using h.1
    have hs : seen 4 f = true := by
      rcases reach 4 f with h'|h'
      · omega
      · exact h'.2.1
    obtain ⟨i,hi,b⟩ := (seen_iff 4 f).mp hs
    have s := (seen_iff (n+1) f).mpr ⟨i,by omega,b⟩
    have z : debit t n = 0 := by unfold debit; omega
    change 2 * (gap n f + bit (!seen (n+1) f)) + (pay n t f + bit (f n) * debit t n) = t
    rw [s,z]
    simpa [bit] using ih

theorem line_cmp {e : Bool} {n t : ℕ} {f : Row} (h : t ≤ 2*n)
    (he : e = true → fit n t f = true) : cmp e (2*t) (due n t f) := by
  rw [due_eq]
  constructor
  · have h₁ := ray_bound n t f h
    have h₂ := ray_bound n t (rev n f) h
    omega
  · intro a; specialize he a
    simp only [fit, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [ray_tight n t f he.1.1.1 he.1.2, ray_tight n t (rev n f) he.1.1.1 he.2]
    omega

def cap (n : ℕ) := min n 9

/-- Collapse the middle of each long line to a single representative. -/
def sh (n i : ℕ) := if n ≤ 9 ∨ i < 4 then i else 4 + (i - (n-5))

theorem sh_lt {n i : ℕ} (h : i<n) : sh n i < cap n := by
  unfold sh cap
  split <;> omega

theorem sh_eq {n i : ℕ} (_h : i<n) (l : n ≤ 9) : sh n i = i := by
  unfold sh; split <;> omega

theorem sh_flip {n i : ℕ} (h : i<n) : sh n (flipI n i) = flipI (cap n) (sh n i) := by
  by_cases b : n ≤ 9
  · rw [sh_eq (by unfold flipI; omega) b, sh_eq h b, show cap n = n by unfold cap; omega]
  unfold sh cap flipI
  split <;> split <;> omega

theorem debit_sh {n i t : ℕ} (h : i<n) (a : t ≤ 8) : debit t (sh n i) = debit t i := by
  by_cases b : n ≤ 9
  · rw [sh_eq h b]
  unfold sh debit; split <;> omega

theorem tax_sh {n i t : ℕ} (h : i<n) (a : t ≤ 8) : tax (cap n) t (sh n i) = tax n t i := by
  unfold tax
  rw [← sh_flip h, debit_sh h a, debit_sh (by unfold flipI; omega) a]

theorem fit_sh {n t : ℕ} {f : Row} (h : fit (cap n) t f = true) :
    fit n t (fun i => f (sh n i)) = true := by
  have l : min n 4 = min (cap n) 4 := by unfold cap; omega
  have e : endOK n t (fun i => f (sh n i)) = endOK (cap n) t f := by
    apply endOK_eq l
    intro i hi; rw [show sh n i = i by unfold sh; split <;> omega]
  have r : endOK n t (rev n (fun i => f (sh n i))) =
      endOK (cap n) t (rev (cap n) f) := by
    apply endOK_eq l
    intro i hi; unfold rev; dsimp only
    rw [sh_flip (by omega : i<n),show sh n i = i by unfold sh; split <;> omega]
  simp only [fit, Bool.and_eq_true, decide_eq_true_eq,e,r] at h ⊢
  exact ⟨⟨⟨h.1.1.1, le_trans h.1.1.2 (by unfold cap; omega)⟩,h.1.2⟩,h.2⟩

end Rook

namespace Rook

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => every n f && f n

theorem of_every {n : ℕ} {f : ℕ → Bool} (h : every n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro i hi
    by_cases b : i=n
    · rw [b]; exact h.2
    · exact ih h.1 i (by omega)

structure Plan where
  r : ℕ → ℕ
  c : ℕ → ℕ
  board : Board

def test (m n : ℕ) (p : Plan) : Bool :=
  every m (fun i => fit n (p.r i) (p.board i)) &&
  every n (fun j => fit m (p.c j) (tr p.board j)) &&
  every m (fun i => every n (fun j =>
    let t := tax n (p.r i) j + tax m (p.c j) i
    decide (t ≤ 8) && (!p.board i j || t == 8)))

def expand (m n : ℕ) (p : Plan) : Board := fun i j => p.board (sh m i) (sh n j)
def liftR (m : ℕ) (r : ℕ → ℕ) : ℕ → ℕ := fun i => r (sh m i)

theorem certify {m n : ℕ} {p : Plan} (h : test (cap m) (cap n) p = true)
    {e : Bool} {B : Board} (he : e = true → B = expand m n p) :
    cmp e (moves m n B + tot m (liftR m p.r) + tot n (liftR n p.c)) (4*(m*n)) := by
  simp only [test,Bool.and_eq_true] at h
  have row (i : ℕ) (hi : i<m) := of_every h.1.1 _ (sh_lt hi)
  have col (j : ℕ) (hj : j<n) := of_every h.1.2 _ (sh_lt hj)
  apply combine
  · intro i hi
    have r := fit_sh (row i hi)
    apply line_cmp
    · simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at r
      exact r.1.1.2
    · intro a; rw [he a]; exact r
  · intro j hj
    have c := fit_sh (col j hj)
    apply line_cmp
    · simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at c
      exact c.1.1.2
    · intro a; rw [he a]; exact c
  · intro i hi j hj
    have r := row i hi
    have c := col j hj
    simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at r c
    have a := of_every (of_every h.2 _ (sh_lt hi)) _ (sh_lt hj)
    simp only [Bool.and_eq_true,decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, tax_sh hj r.1.1.1, tax_sh hi c.1.1.1] at a
    unfold liftR
    constructor
    · cases B i j <;> simp only [bit, ite_true, Bool.false_eq_true, if_false,
          Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.mul_one] <;> omega
    · intro u
      rw [he u]
      unfold expand
      rcases a.2 with h₀|h₈
      · rw [h₀]; simp [bit]
      · rw [h₈,Nat.mul_comm]

theorem sum_lift (n : ℕ) (r : ℕ → ℕ) :
    tot n (liftR n r) = tot (cap n) r + (n-9)*r 4 := by
  by_cases h : n ≤ 9
  · have e : liftR n r = r := by
      funext i; simp only [liftR,sh, h,true_or,if_true]
    rw [e, show cap n = n by unfold cap; omega, show n-9 = 0 by omega]
    simp
  let k := n-9
  have a : (fun i => liftR n r (4+i)) = fun i => r (4+(i-k)) := by
    funext i
    unfold liftR sh
    congr 1; unfold k; split <;> omega
  have b : tot 4 (liftR n r) = tot 4 r := by
    apply extTot; intro i hi; simp [liftR,sh,hi]
  have s := join 4 (k+5) (liftR n r)
  rw [show 4+(k+5) = n by unfold k; omega,b,a,join k 5] at s
  have c : tot k (fun i => r (4+(i-k))) = k*r 4 := by
    rw [← flat]
    apply extTot; intro i hi; rw [show i-k = 0 by omega,Nat.add_zero]
  rw [c] at s
  simp only [Nat.add_sub_cancel_left] at s
  have d := join 4 5 r
  rw [show cap n = 4+5 by unfold cap; omega,d,s]
  unfold k
  omega

def scores (m n : ℕ) : Set ℕ := {z | ∃ B : Board, moves m n B = z}

theorem exact_max {m n v : ℕ} (p : Plan) (h : test (cap m) (cap n) p = true)
    (arith : v + (tot (cap m) p.r + (m-9)*p.r 4) +
      (tot (cap n) p.c + (n-9)*p.c 4) = 4*(m*n)) :
    IsGreatest (scores m n) v := by
  rw [← sum_lift,← sum_lift] at arith
  constructor
  · refine ⟨expand m n p,?_⟩
    have a := (certify h (e := true) (B := expand m n p) (fun _ => rfl)).2 rfl
    omega
  · rintro z ⟨B,rfl⟩
    have a := (certify h (e := false) (B := B) (by simp)).1
    omega

end Rook

namespace Rook

/-- Number of legal moves in a maximizing configuration, shorter side first. -/
def formula (m n : ℕ) : ℕ :=
  if m = 1 then max (n-1) (2*n-4)
  else if m = 2 then (if n=2 then 4 else if n=3 then 7 else 4*n-6)
  else if m = 3 then 6*n-6
  else if m = 4 then 9*n-8
  else if m = 5 then 12*n-12
  else if m = 6 then (if n=6 then 76 else if n=7 then 91 else 16*n-22)
  else 4*(m-2)*(n-2)+8

def atN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::_, 0 => a
  | _::as, i+1 => atN as i

/-- Column masks use the least significant bit for the top row. -/
def pack (r c w : List ℕ) : Plan :=
  ⟨atN r, atN c, fun i j => ((atN w j / (2^i)) % 2) == 1⟩

/-- All templates are independently checked by the kernel. -/
def template : ℕ → ℕ → Plan
  | 1, 1 => pack [2] [2] [1]
  | 1, 2 => pack [3] [2, 2] [1, 0]
  | 1, 3 => pack [4] [2, 2, 2] [1, 0, 1]
  | 1, 4 => pack [4] [2, 2, 2, 2] [1, 0, 0, 1]
  | 1, 5 => pack [4] [2, 2, 2, 2, 2] [1, 0, 0, 0, 1]
  | 1, 6 => pack [4] [2, 2, 2, 2, 2, 2] [1, 0, 0, 0, 0, 1]
  | 1, 7 => pack [4] [2, 2, 2, 2, 2, 2, 2] [1, 0, 0, 0, 0, 0, 1]
  | 1, 8 => pack [4] [2, 2, 2, 2, 2, 2, 2, 2] [1, 0, 0, 0, 0, 0, 0, 1]
  | 1, 9 => pack [4] [2, 2, 2, 2, 2, 2, 2, 2, 2] [1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 2, 2 => pack [2, 2] [4, 4] [1, 2]
  | 2, 3 => pack [4, 4] [3, 3, 3] [1, 2, 1]
  | 2, 4 => pack [4, 4] [3, 4, 4, 3] [1, 2, 2, 1]
  | 2, 5 => pack [4, 4] [3, 4, 4, 4, 3] [1, 2, 0, 2, 1]
  | 2, 6 => pack [4, 4] [3, 4, 4, 4, 4, 3] [1, 2, 0, 0, 2, 1]
  | 2, 7 => pack [4, 4] [3, 4, 4, 4, 4, 4, 3] [1, 2, 0, 0, 0, 2, 1]
  | 2, 8 => pack [4, 4] [3, 4, 4, 4, 4, 4, 4, 3] [1, 2, 0, 0, 0, 0, 2, 1]
  | 2, 9 => pack [4, 4] [3, 4, 4, 4, 4, 4, 4, 4, 3] [1, 2, 0, 0, 0, 0, 0, 2, 1]
  | 3, 3 => pack [4, 4, 4] [4, 4, 4] [5, 2, 5]
  | 3, 4 => pack [4, 4, 4] [4, 5, 5, 4] [5, 2, 2, 5]
  | 3, 5 => pack [4, 4, 4] [4, 5, 6, 5, 4] [5, 2, 0, 2, 5]
  | 3, 6 => pack [4, 4, 4] [4, 5, 6, 6, 5, 4] [5, 2, 0, 0, 2, 5]
  | 3, 7 => pack [4, 4, 4] [4, 5, 6, 6, 6, 5, 4] [5, 2, 0, 0, 0, 2, 5]
  | 3, 8 => pack [4, 4, 4] [4, 5, 6, 6, 6, 6, 5, 4] [5, 2, 0, 0, 0, 0, 2, 5]
  | 3, 9 => pack [4, 4, 4] [4, 5, 6, 6, 6, 6, 6, 5, 4] [5, 2, 0, 0, 0, 0, 0, 2, 5]
  | 4, 4 => pack [3, 4, 4, 3] [5, 6, 6, 5] [9, 2, 4, 9]
  | 4, 5 => pack [3, 4, 4, 3] [5, 6, 7, 6, 5] [9, 2, 4, 2, 9]
  | 4, 6 => pack [3, 4, 4, 3] [5, 6, 7, 7, 6, 5] [9, 2, 4, 4, 2, 9]
  | 4, 7 => pack [3, 4, 4, 3] [5, 6, 7, 7, 7, 6, 5] [9, 2, 4, 2, 4, 2, 9]
  | 4, 8 => pack [3, 4, 4, 3] [5, 6, 7, 7, 7, 7, 6, 5] [9, 2, 4, 2, 2, 4, 2, 9]
  | 4, 9 => pack [3, 4, 4, 3] [5, 6, 7, 7, 7, 7, 7, 6, 5] [9, 2, 4, 2, 2, 2, 4, 2, 9]
  | 5, 5 => pack [4, 6, 6, 6, 4] [4, 6, 6, 6, 4] [18, 9, 4, 18, 9]
  | 5, 6 => pack [4, 6, 6, 6, 4] [4, 6, 7, 7, 6, 4] [18, 9, 4, 4, 18, 9]
  | 5, 7 => pack [4, 6, 6, 6, 4] [4, 6, 7, 8, 7, 6, 4] [18, 9, 4, 17, 4, 18, 9]
  | 5, 8 => pack [4, 6, 6, 6, 4] [4, 6, 7, 8, 8, 7, 6, 4] [18, 9, 4, 17, 17, 4, 18, 9]
  | 5, 9 => pack [4, 6, 6, 6, 4] [4, 6, 7, 8, 8, 8, 7, 6, 4] [18, 9, 4, 17, 17, 17, 4, 18, 9]
  | 6, 6 => pack [3, 5, 6, 6, 5, 3] [5, 7, 8, 8, 7, 5] [34, 17, 8, 4, 34, 17]
  | 6, 7 => pack [4, 6, 8, 8, 6, 4] [4, 6, 7, 7, 7, 6, 4] [34, 17, 4, 8, 4, 34, 17]
  | 6, 8 => pack [4, 6, 8, 8, 6, 4] [4, 6, 7, 8, 8, 7, 6, 4] [34, 17, 4, 8, 4, 8, 34, 17]
  | 6, 9 => pack [4, 6, 8, 8, 6, 4] [4, 6, 7, 8, 8, 8, 7, 6, 4] [34, 17, 4, 8, 33, 4, 8, 34, 17]
  | 7, 7 => pack [4, 6, 8, 8, 8, 6, 4] [4, 6, 8, 8, 8, 6, 4] [62, 65, 65, 65, 65, 65, 62]
  | 7, 8 => pack [4, 6, 8, 8, 8, 6, 4] [4, 6, 8, 8, 8, 8, 6, 4] [62, 65, 65, 65, 65, 65, 65, 62]
  | 7, 9 => pack [4, 6, 8, 8, 8, 6, 4] [4, 6, 8, 8, 8, 8, 8, 6, 4] [62, 65, 65, 65, 65, 65, 65, 65, 62]
  | 8, 8 => pack [4, 6, 8, 8, 8, 8, 6, 4] [4, 6, 8, 8, 8, 8, 6, 4] [126, 129, 129, 129, 129, 129, 129, 126]
  | 8, 9 => pack [4, 6, 8, 8, 8, 8, 6, 4] [4, 6, 8, 8, 8, 8, 8, 6, 4] [126, 129, 129, 129, 129, 129, 129, 129, 126]
  | 9, 9 => pack [4, 6, 8, 8, 8, 8, 8, 6, 4] [4, 6, 8, 8, 8, 8, 8, 6, 4] [254, 257, 257, 257, 257, 257, 257, 257, 254]
  | _, _ => pack [] [] []

end Rook

namespace Rook

set_option maxHeartbeats 5000000 in
theorem checked (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ 9) :
    test m n (template m n) = true := by
  have hn1 : 1 ≤ n := by omega
  interval_cases n <;> interval_cases m <;> decide +kernel

theorem arith (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    let p := template (cap m) (cap n)
    formula m n + (tot (cap m) p.r + (m-9)*p.r 4) +
      (tot (cap n) p.c + (n-9)*p.c 4) = 4*(m*n) := by
  dsimp only
  by_cases hn : n ≤ 9
  · have hn1 : 1 ≤ n := by omega
    interval_cases n <;> interval_cases m <;> decide +kernel
  rw [show cap n = 9 by unfold cap; omega]
  by_cases h : m ≤ 8
  · rw [show cap m = m by unfold cap; omega]
    have n2 : n ≠ 2 := by omega
    have n3 : n ≠ 3 := by omega
    have n6 : n ≠ 6 := by omega
    have n7 : n ≠ 7 := by omega
    interval_cases m <;> norm_num [formula,n2,n3,n6,n7,template,pack,tot,atN] <;> omega
  rw [show cap m = 9 by unfold cap; omega]
  have e : formula m n = 4*(m-2)*(n-2)+8 := by
    unfold formula
    split_ifs <;> omega
  rw [e]
  change 4*(m-2)*(n-2)+8 + (60 + (m-9)*8) + (60 + (n-9)*8) = 4*(m*n)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 9 ≤ m by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n by omega)
  rw [show m-2 = 7+u by omega, show n-2 = 7+v by omega,
    show m-9 = u by omega, show n-9 = v by omega, hu, hv]
  ring

/-- The exact rectangular rook maximum, with the shorter side first. -/
theorem rectangle (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsGreatest (scores m n) (formula m n) := by
  apply exact_max (template (cap m) (cap n))
  · apply checked <;> unfold cap <;> omega
  · exact arith m n hm hmn

theorem transpose (m n : ℕ) : scores m n = scores n m := by
  ext z
  constructor <;> rintro ⟨B,rfl⟩ <;> exact ⟨tr B, Nat.add_comm _ _⟩

theorem rook_maximum (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsGreatest (scores m n) (formula (min m n) (max m n)) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h,max_eq_right h]; exact rectangle m n hm h
  · rw [min_eq_right h,max_eq_left h,transpose m n]; exact rectangle n m hn h

end Rook
#print Rook.legal
#print Rook.incoming
#print Rook.ray
#print Rook.along
#print Rook.moves
#print Rook.scores
#print Rook.formula
#check Rook.legal_iff
#check Rook.ray_id
#check Rook.total_moves
#check Rook.ray_bound
#check Rook.combine
#check Rook.fit_sh
#check Rook.certify
#check Rook.sum_lift
#check Rook.checked
#check Rook.arith
#check Rook.rectangle
#check Rook.transpose
#check Rook.rook_maximum
#print axioms Rook.legal_iff
#print axioms Rook.ray_id
#print axioms Rook.total_moves
#print axioms Rook.ray_bound
#print axioms Rook.combine
#print axioms Rook.fit_sh
#print axioms Rook.certify
#print axioms Rook.sum_lift
#print axioms Rook.checked
#print axioms Rook.arith
#print axioms Rook.rectangle
#print axioms Rook.transpose
#print axioms Rook.rook_maximum
