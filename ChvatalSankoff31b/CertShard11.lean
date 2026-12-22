module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard11_c0 : checkRange mainTree 2424 27 = true := rfl
theorem shard11_c1 : checkRange mainTree 2451 28 = true := rfl
theorem shard11_c2 : checkRange mainTree 2479 27 = true := rfl
theorem shard11_c3 : checkRange mainTree 2506 28 = true := rfl
theorem shard11_c4 : checkRange mainTree 2534 28 = true := rfl
theorem shard11_c5 : checkRange mainTree 2562 27 = true := rfl
theorem shard11_c6 : checkRange mainTree 2589 28 = true := rfl
theorem shard11_c7 : checkRange mainTree 2617 28 = true := rfl

theorem shard11_ok : ∀ i, 2424 ≤ i → i < 2645 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 2451 then
    exact checkRange_sound shard11_c0 i (by omega) (by omega)
  else
  if h1 : i < 2479 then
    exact checkRange_sound shard11_c1 i (by omega) (by omega)
  else
  if h2 : i < 2506 then
    exact checkRange_sound shard11_c2 i (by omega) (by omega)
  else
  if h3 : i < 2534 then
    exact checkRange_sound shard11_c3 i (by omega) (by omega)
  else
  if h4 : i < 2562 then
    exact checkRange_sound shard11_c4 i (by omega) (by omega)
  else
  if h5 : i < 2589 then
    exact checkRange_sound shard11_c5 i (by omega) (by omega)
  else
  if h6 : i < 2617 then
    exact checkRange_sound shard11_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard11_c7 i (by omega) (by omega)

end ChvatalSankoff31b
