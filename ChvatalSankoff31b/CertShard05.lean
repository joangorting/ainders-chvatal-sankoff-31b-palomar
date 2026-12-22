module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard05_c0 : checkRange mainTree 1102 27 = true := rfl
theorem shard05_c1 : checkRange mainTree 1129 28 = true := rfl
theorem shard05_c2 : checkRange mainTree 1157 27 = true := rfl
theorem shard05_c3 : checkRange mainTree 1184 28 = true := rfl
theorem shard05_c4 : checkRange mainTree 1212 27 = true := rfl
theorem shard05_c5 : checkRange mainTree 1239 28 = true := rfl
theorem shard05_c6 : checkRange mainTree 1267 27 = true := rfl
theorem shard05_c7 : checkRange mainTree 1294 28 = true := rfl

theorem shard05_ok : ∀ i, 1102 ≤ i → i < 1322 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 1129 then
    exact checkRange_sound shard05_c0 i (by omega) (by omega)
  else
  if h1 : i < 1157 then
    exact checkRange_sound shard05_c1 i (by omega) (by omega)
  else
  if h2 : i < 1184 then
    exact checkRange_sound shard05_c2 i (by omega) (by omega)
  else
  if h3 : i < 1212 then
    exact checkRange_sound shard05_c3 i (by omega) (by omega)
  else
  if h4 : i < 1239 then
    exact checkRange_sound shard05_c4 i (by omega) (by omega)
  else
  if h5 : i < 1267 then
    exact checkRange_sound shard05_c5 i (by omega) (by omega)
  else
  if h6 : i < 1294 then
    exact checkRange_sound shard05_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard05_c7 i (by omega) (by omega)

end ChvatalSankoff31b
