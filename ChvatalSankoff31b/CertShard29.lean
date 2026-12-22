module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard29_c0 : checkRange mainTree 6392 27 = true := rfl
theorem shard29_c1 : checkRange mainTree 6419 28 = true := rfl
theorem shard29_c2 : checkRange mainTree 6447 27 = true := rfl
theorem shard29_c3 : checkRange mainTree 6474 28 = true := rfl
theorem shard29_c4 : checkRange mainTree 6502 28 = true := rfl
theorem shard29_c5 : checkRange mainTree 6530 27 = true := rfl
theorem shard29_c6 : checkRange mainTree 6557 28 = true := rfl
theorem shard29_c7 : checkRange mainTree 6585 28 = true := rfl

theorem shard29_ok : ∀ i, 6392 ≤ i → i < 6613 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 6419 then
    exact checkRange_sound shard29_c0 i (by omega) (by omega)
  else
  if h1 : i < 6447 then
    exact checkRange_sound shard29_c1 i (by omega) (by omega)
  else
  if h2 : i < 6474 then
    exact checkRange_sound shard29_c2 i (by omega) (by omega)
  else
  if h3 : i < 6502 then
    exact checkRange_sound shard29_c3 i (by omega) (by omega)
  else
  if h4 : i < 6530 then
    exact checkRange_sound shard29_c4 i (by omega) (by omega)
  else
  if h5 : i < 6557 then
    exact checkRange_sound shard29_c5 i (by omega) (by omega)
  else
  if h6 : i < 6585 then
    exact checkRange_sound shard29_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard29_c7 i (by omega) (by omega)

end ChvatalSankoff31b
