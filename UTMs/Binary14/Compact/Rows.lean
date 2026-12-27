module

public import UTMs.Binary14.Compact.Lookup

/-!
# Reading a panel out of a printed lookup region

One region has twice as many rows as a panel. Shift it by the parent
address to expose the child. In each of eight groups only the signals
in the first row are read. The remaining rows supply zeros for printing.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

def rows (f : ℕ → Bits) (i n : ℕ) := (range' i n).flatMap f

@[simp] theorem rows_length {f : ℕ → Bits} {w : ℕ} (h : ∀ i, (f i).length = w) (i n : ℕ) :
    (rows f i n).length = w*n := by rw [rows, Counter.uniform_length h, length_range']

theorem rows_add (f : ℕ → Bits) (i m n : ℕ) :
    rows f i (m+n) = rows f i m ++ rows f (i+m) n := by
  simp only [rows, ← flatMap_append, show i+m = i+1*m by omega, range'_append]

theorem rows_slice {f : ℕ → Bits} {w : ℕ} (h : ∀ i, (f i).length = w)
    (i m n : ℕ) (hl : i+m ≤ n) : At (rows f 0 n) (i*w) (rows f i m) := by
  rw [show n = i+m+(n-(i+m)) by omega, rows_add, rows_add, Nat.zero_add]
  exact ⟨_, _, rfl, by rw [rows_length h, Nat.mul_comm]⟩

theorem rows_shift (f : ℕ → Bits) (i n : ℕ) :
    rows f i n = rows (fun j => f (i+j)) 0 n := by
  simp only [rows, range'_eq_map_range, flatMap_map, Nat.zero_add]

namespace Rules

variable {α : Type} (T : Rules α)

/-- The first three regions print one more band of ones than the others. -/
def fill (l : ℕ) := if l < 3 then 3*T.s else 2*T.s

theorem fill_bound (l : ℕ) : T.fill l ≤ 6*T.s := by unfold fill; split <;> omega

def bits (l i : ℕ) := columns T.s T.k (T.ask l i)

theorem bits_length (l i : ℕ) : (T.bits l i).length = T.s :=
  columns_length T.fits (T.ask_length _ _)

def line (l i : ℕ) := tile T.s (T.fill l) (T.bits l i)
def region (l : ℕ) := rows (T.line l) 0 (2*T.r)

structure Row (w : Bits) : Prop where
  length : w.length = T.width
  zeros : At w (8*T.s) (replicate (16*(T.s+2)) false)

theorem row_tile {a : ℕ} {w : Bits} (hw : w.length = T.s) (ha : a ≤ 6*T.s) :
    T.Row (tile T.s a w) :=
  ⟨tile_length hw ha, tile_zeros hw ha T.s_ge⟩

theorem line_row (l i : ℕ) : T.Row (T.line l i) :=
  T.row_tile (T.bits_length _ _) (T.fill_bound _)

theorem region_length (l : ℕ) : (T.region l).length = 4*T.h := by
  rw [region, rows_length (fun i => (T.line_row l i).length), Nat.mul_comm, Nat.mul_assoc,
    h_eq]
  omega

def Signals (g : ℕ) (x : α) (w : Bits) :=
  At w (2*offset T.k g) (coded (T.code x g))

def Panel (x : α) (w : Bits) :=
  ∃ f : ℕ → Bits, (∀ i, T.Row (f i)) ∧ (∀ g < 8, T.Signals g x (f (T.u*g))) ∧
    w = rows f 0 T.r

theorem panel_length {x : α} {w : Bits} (hw : T.Panel x w) : w.length = 2*T.h := by
  obtain ⟨f, hf, _, rfl⟩ := hw
  rw [rows_length (fun i => (hf i).length), Nat.mul_comm, h_eq]

/-- Initial data use the same signal values on every row. -/
def initialRow (x : α) := tile T.s 0 (columns T.s T.k (T.code x))

def initialPanel (x : α) := rows (fun _ => T.initialRow x) 0 T.r

theorem initial_ok (x : α) : T.Panel x (T.initialPanel x) := by
  refine ⟨fun _ => T.initialRow x, fun _ =>
    T.row_tile (columns_length T.fits (T.code_length x)) (Nat.zero_le _), ?_, rfl⟩
  intro g hg
  exact ((columns_at T.s (T.code_length x) hg).right _).right _

theorem lookup (x : α) {q t : ℕ} (hq : q < 4) (ht : t < (T.out x q).length) :
    ∃ w, T.Panel (T.out x q)[t] w ∧
      At (T.region (select (T.move x) (grid q t))) ((T.r - T.number x)*T.width) w := by
  let l := select (T.move x) (grid q t)
  let i := T.r - T.number x
  refine ⟨rows (T.line l) i T.r, ?_,
    rows_slice (fun j => (T.line_row l j).length) _ _ _ (by omega)⟩
  refine ⟨fun j => T.line l (i+j), fun _ => T.line_row _ _, ?_, rows_shift _ _ _⟩
  intro g hg
  have h := columns_at T.s (T.ask_length l (i+T.u*g)) hg
  rw [T.ask_eq x hq ht] at h
  exact (h.right _).right _

end Rules

end UTMs.Binary14.Compact
