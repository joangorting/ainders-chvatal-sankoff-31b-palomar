module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard21_c0 : checkRange mainTree 4629 27 = true := rfl
theorem shard21_c1 : checkRange mainTree 4656 28 = true := rfl
theorem shard21_c2 : checkRange mainTree 4684 27 = true := rfl
theorem shard21_c3 : checkRange mainTree 4711 28 = true := rfl
theorem shard21_c4 : checkRange mainTree 4739 27 = true := rfl
theorem shard21_c5 : checkRange mainTree 4766 28 = true := rfl
theorem shard21_c6 : checkRange mainTree 4794 27 = true := rfl
theorem shard21_c7 : checkRange mainTree 4821 28 = true := rfl

theorem shard21_ok : ∀ i, 4629 ≤ i → i < 4849 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 4656 then
    exact checkRange_sound shard21_c0 i (by omega) (by omega)
  else
  if h1 : i < 4684 then
    exact checkRange_sound shard21_c1 i (by omega) (by omega)
  else
  if h2 : i < 4711 then
    exact checkRange_sound shard21_c2 i (by omega) (by omega)
  else
  if h3 : i < 4739 then
    exact checkRange_sound shard21_c3 i (by omega) (by omega)
  else
  if h4 : i < 4766 then
    exact checkRange_sound shard21_c4 i (by omega) (by omega)
  else
  if h5 : i < 4794 then
    exact checkRange_sound shard21_c5 i (by omega) (by omega)
  else
  if h6 : i < 4821 then
    exact checkRange_sound shard21_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard21_c7 i (by omega) (by omega)

end ChvatalSankoff31b
