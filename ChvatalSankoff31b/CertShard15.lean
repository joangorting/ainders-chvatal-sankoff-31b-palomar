module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard15_c0 : checkRange mainTree 3306 27 = true := rfl
theorem shard15_c1 : checkRange mainTree 3333 28 = true := rfl
theorem shard15_c2 : checkRange mainTree 3361 27 = true := rfl
theorem shard15_c3 : checkRange mainTree 3388 28 = true := rfl
theorem shard15_c4 : checkRange mainTree 3416 28 = true := rfl
theorem shard15_c5 : checkRange mainTree 3444 27 = true := rfl
theorem shard15_c6 : checkRange mainTree 3471 28 = true := rfl
theorem shard15_c7 : checkRange mainTree 3499 28 = true := rfl

theorem shard15_ok : ∀ i, 3306 ≤ i → i < 3527 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 3333 then
    exact checkRange_sound shard15_c0 i (by omega) (by omega)
  else
  if h1 : i < 3361 then
    exact checkRange_sound shard15_c1 i (by omega) (by omega)
  else
  if h2 : i < 3388 then
    exact checkRange_sound shard15_c2 i (by omega) (by omega)
  else
  if h3 : i < 3416 then
    exact checkRange_sound shard15_c3 i (by omega) (by omega)
  else
  if h4 : i < 3444 then
    exact checkRange_sound shard15_c4 i (by omega) (by omega)
  else
  if h5 : i < 3471 then
    exact checkRange_sound shard15_c5 i (by omega) (by omega)
  else
  if h6 : i < 3499 then
    exact checkRange_sound shard15_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard15_c7 i (by omega) (by omega)

end ChvatalSankoff31b
