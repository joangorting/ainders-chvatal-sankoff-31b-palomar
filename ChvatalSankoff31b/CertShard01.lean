module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard01_c0 : checkRange mainTree 220 27 = true := rfl
theorem shard01_c1 : checkRange mainTree 247 28 = true := rfl
theorem shard01_c2 : checkRange mainTree 275 27 = true := rfl
theorem shard01_c3 : checkRange mainTree 302 28 = true := rfl
theorem shard01_c4 : checkRange mainTree 330 27 = true := rfl
theorem shard01_c5 : checkRange mainTree 357 28 = true := rfl
theorem shard01_c6 : checkRange mainTree 385 27 = true := rfl
theorem shard01_c7 : checkRange mainTree 412 28 = true := rfl

theorem shard01_ok : ∀ i, 220 ≤ i → i < 440 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 247 then
    exact checkRange_sound shard01_c0 i (by omega) (by omega)
  else
  if h1 : i < 275 then
    exact checkRange_sound shard01_c1 i (by omega) (by omega)
  else
  if h2 : i < 302 then
    exact checkRange_sound shard01_c2 i (by omega) (by omega)
  else
  if h3 : i < 330 then
    exact checkRange_sound shard01_c3 i (by omega) (by omega)
  else
  if h4 : i < 357 then
    exact checkRange_sound shard01_c4 i (by omega) (by omega)
  else
  if h5 : i < 385 then
    exact checkRange_sound shard01_c5 i (by omega) (by omega)
  else
  if h6 : i < 412 then
    exact checkRange_sound shard01_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard01_c7 i (by omega) (by omega)

end ChvatalSankoff31b
