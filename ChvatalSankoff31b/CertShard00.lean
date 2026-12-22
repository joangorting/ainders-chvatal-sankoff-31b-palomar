module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard00_c0 : checkRange mainTree 0 27 = true := rfl
theorem shard00_c1 : checkRange mainTree 27 28 = true := rfl
theorem shard00_c2 : checkRange mainTree 55 27 = true := rfl
theorem shard00_c3 : checkRange mainTree 82 28 = true := rfl
theorem shard00_c4 : checkRange mainTree 110 27 = true := rfl
theorem shard00_c5 : checkRange mainTree 137 28 = true := rfl
theorem shard00_c6 : checkRange mainTree 165 27 = true := rfl
theorem shard00_c7 : checkRange mainTree 192 28 = true := rfl

theorem shard00_ok : ∀ i, 0 ≤ i → i < 220 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 27 then
    exact checkRange_sound shard00_c0 i (by omega) (by omega)
  else
  if h1 : i < 55 then
    exact checkRange_sound shard00_c1 i (by omega) (by omega)
  else
  if h2 : i < 82 then
    exact checkRange_sound shard00_c2 i (by omega) (by omega)
  else
  if h3 : i < 110 then
    exact checkRange_sound shard00_c3 i (by omega) (by omega)
  else
  if h4 : i < 137 then
    exact checkRange_sound shard00_c4 i (by omega) (by omega)
  else
  if h5 : i < 165 then
    exact checkRange_sound shard00_c5 i (by omega) (by omega)
  else
  if h6 : i < 192 then
    exact checkRange_sound shard00_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard00_c7 i (by omega) (by omega)

end ChvatalSankoff31b
