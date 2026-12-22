module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard02_c0 : checkRange mainTree 440 27 = true := rfl
theorem shard02_c1 : checkRange mainTree 467 28 = true := rfl
theorem shard02_c2 : checkRange mainTree 495 27 = true := rfl
theorem shard02_c3 : checkRange mainTree 522 28 = true := rfl
theorem shard02_c4 : checkRange mainTree 550 28 = true := rfl
theorem shard02_c5 : checkRange mainTree 578 27 = true := rfl
theorem shard02_c6 : checkRange mainTree 605 28 = true := rfl
theorem shard02_c7 : checkRange mainTree 633 28 = true := rfl

theorem shard02_ok : ∀ i, 440 ≤ i → i < 661 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 467 then
    exact checkRange_sound shard02_c0 i (by omega) (by omega)
  else
  if h1 : i < 495 then
    exact checkRange_sound shard02_c1 i (by omega) (by omega)
  else
  if h2 : i < 522 then
    exact checkRange_sound shard02_c2 i (by omega) (by omega)
  else
  if h3 : i < 550 then
    exact checkRange_sound shard02_c3 i (by omega) (by omega)
  else
  if h4 : i < 578 then
    exact checkRange_sound shard02_c4 i (by omega) (by omega)
  else
  if h5 : i < 605 then
    exact checkRange_sound shard02_c5 i (by omega) (by omega)
  else
  if h6 : i < 633 then
    exact checkRange_sound shard02_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard02_c7 i (by omega) (by omega)

end ChvatalSankoff31b
