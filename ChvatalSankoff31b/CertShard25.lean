module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard25_c0 : checkRange mainTree 5510 27 = true := rfl
theorem shard25_c1 : checkRange mainTree 5537 28 = true := rfl
theorem shard25_c2 : checkRange mainTree 5565 27 = true := rfl
theorem shard25_c3 : checkRange mainTree 5592 28 = true := rfl
theorem shard25_c4 : checkRange mainTree 5620 28 = true := rfl
theorem shard25_c5 : checkRange mainTree 5648 27 = true := rfl
theorem shard25_c6 : checkRange mainTree 5675 28 = true := rfl
theorem shard25_c7 : checkRange mainTree 5703 28 = true := rfl

theorem shard25_ok : ∀ i, 5510 ≤ i → i < 5731 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 5537 then
    exact checkRange_sound shard25_c0 i (by omega) (by omega)
  else
  if h1 : i < 5565 then
    exact checkRange_sound shard25_c1 i (by omega) (by omega)
  else
  if h2 : i < 5592 then
    exact checkRange_sound shard25_c2 i (by omega) (by omega)
  else
  if h3 : i < 5620 then
    exact checkRange_sound shard25_c3 i (by omega) (by omega)
  else
  if h4 : i < 5648 then
    exact checkRange_sound shard25_c4 i (by omega) (by omega)
  else
  if h5 : i < 5675 then
    exact checkRange_sound shard25_c5 i (by omega) (by omega)
  else
  if h6 : i < 5703 then
    exact checkRange_sound shard25_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard25_c7 i (by omega) (by omega)

end ChvatalSankoff31b
