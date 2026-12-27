module

public import UTMs.Binary14.Compact.Image
public import UTMs.Binary14.Compact.Bytes

/-!
# Streaming a tape to a byte sink

The same code can write byte arrays to a file or concatenate them in
memory. The theorem characterizes the concatenation of all writes.
Only the final byte may contain padding, always with zero bits.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Buffer (unpack padding)

theorem unpack_append (a b : ByteArray) : unpack (a ++ b) = unpack a ++ unpack b := by
  rw [unpack, ByteArray.data_append, Array.toList_append, flatMap_append]; rfl

namespace Image

section

variable {m : Type → Type} [Monad m]

def loop (f : Buffer → m Buffer) : ℕ → Buffer → m Buffer
  | 0, b => pure b
  | n+1, b => f b >>= loop f n

def stream (put : ByteArray → m Unit) : Image → Buffer → m Buffer
  | .block x, b => do
    let v := b ++ x
    put v.front
    pure v.pending
  | .app x y, b => x.stream put b >>= y.stream put
  | .rep n x, b => loop (x.stream put) n b

def emit (put : ByteArray → m Unit) (x : Image) : m Unit := do
  let rest ← x.stream put Buffer.nil
  put rest.finish

end

def save (a : ByteArray) : StateM ByteArray Unit := fun s => ((),s ++ a)

def output (x : Image) : ByteArray := ((x.emit save).run ByteArray.empty).2

def Writes (f : Buffer → StateM ByteArray Buffer) (w : Bits) :=
  ∀ {b : Buffer} {u : Bits}, b.Holds u → ∀ s,
    ∃ r, ((f b).run s).1.Holds r ∧ unpack ((f b).run s).2 ++ r = unpack s ++ u ++ w

theorem Writes.single {x : Buffer} {w : Bits} (hx : x.Holds w) :
    Writes (stream save (.block x)) w := by
  intro b u hb s
  obtain ⟨r, hr,he⟩ := (hb.app hx).split
  rw [stream]
  refine ⟨r,hr,?_⟩
  change unpack (s ++ (b ++ x).front) ++ r = _
  rw [unpack_append, append_assoc, he, append_assoc]

theorem Writes.app {f g : Buffer → StateM ByteArray Buffer} {w v : Bits}
    (hf : Writes f w) (hg : Writes g v) :
    Writes (fun b => f b >>= g) (w ++ v) := by
  intro b u hb s
  obtain ⟨r,hr,he⟩ := hf hb s
  obtain ⟨t,ht,ht'⟩ := hg hr ((f b).run s).2
  rw [he, append_assoc (unpack s ++ u)] at ht'
  exact ⟨t,ht,ht'⟩

theorem Writes.loop {f : Buffer → StateM ByteArray Buffer} {w : Bits}
    (hf : Writes f w) (n : ℕ) : Writes (Image.loop f n) (copies n w) := by
  induction n with
  | zero =>
    intro b u hb s
    exact ⟨u,hb,(append_nil _).symm⟩
  | succ n ih =>
    rw [copies_succ]
    exact hf.app ih

theorem Forms.stream {x : Image} {w : Bits} (h : x.Forms w) : Writes (x.stream save) w := by
  induction h with
  | block h => exact Writes.single h
  | app _ _ ih ih' => exact ih.app ih'
  | rep n _ ih => exact ih.loop n

theorem Forms.output {x : Image} {w : Bits} (h : x.Forms w) :
    unpack x.output = w ++ replicate (padding w.length) false := by
  let p := (x.stream save Buffer.nil).run ByteArray.empty
  obtain ⟨r,hr,he⟩ := h.stream Buffer.nil_ok ByteArray.empty
  change unpack p.2 ++ r = [] ++ [] ++ w at he
  rw [nil_append, nil_append] at he
  have hh := congrArg List.length he
  rw [length_append, Buffer.unpack_length] at hh
  have hp : padding w.length = padding r.length := by
    rw [padding, padding, ← hh, Nat.add_comm, Nat.add_mul_mod_self_left]
  change unpack (p.2 ++ p.1.finish) = _
  change p.1.Holds r at hr
  rw [unpack_append, hr.finish, ← append_assoc, he, hp]

end Image

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

/-- Exact agreement between the serialized image and the word in the
universality theorem. Only trailing blank cells are added. -/
theorem exported :
    unpack (image M c).output =
      inputWord M c ++ replicate (padding (size M.states.length (letters c) c.tape.read)) false := by
  rw [(image_ok M c).output, input_length, letters_ok]

theorem exported_size :
    (image M c).output.size = (size M.states.length (letters c) c.tape.read + 7)/8 := by
  have hh := congrArg List.length (exported M c)
  rw [Buffer.unpack_length, length_append, length_replicate, input_length, letters_ok,
    padding] at hh
  rw [letters_ok]
  omega

end UTMs.Binary14.Compact
