module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard04_c0 : checkRange mainTree 881 27 = true := rfl
theorem shard04_c1 : checkRange mainTree 908 28 = true := rfl
theorem shard04_c2 : checkRange mainTree 936 27 = true := rfl
theorem shard04_c3 : checkRange mainTree 963 28 = true := rfl
theorem shard04_c4 : checkRange mainTree 991 28 = true := rfl
theorem shard04_c5 : checkRange mainTree 1019 27 = true := rfl
theorem shard04_c6 : checkRange mainTree 1046 28 = true := rfl
theorem shard04_c7 : checkRange mainTree 1074 28 = true := rfl

theorem shard04_ok : ∀ i, 881 ≤ i → i < 1102 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 908 then
    exact checkRange_sound shard04_c0 i (by omega) (by omega)
  else
  if h1 : i < 936 then
    exact checkRange_sound shard04_c1 i (by omega) (by omega)
  else
  if h2 : i < 963 then
    exact checkRange_sound shard04_c2 i (by omega) (by omega)
  else
  if h3 : i < 991 then
    exact checkRange_sound shard04_c3 i (by omega) (by omega)
  else
  if h4 : i < 1019 then
    exact checkRange_sound shard04_c4 i (by omega) (by omega)
  else
  if h5 : i < 1046 then
    exact checkRange_sound shard04_c5 i (by omega) (by omega)
  else
  if h6 : i < 1074 then
    exact checkRange_sound shard04_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard04_c7 i (by omega) (by omega)

end ChvatalSankoff31b
