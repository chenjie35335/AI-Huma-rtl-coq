From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate LatestVisibleWrite.
Import PrfEdge.
Module PrfHistory.
Definition port r st :=
  if flag st PhysicalGuard.running then
    if flag st (id (enable r)) then Some (word st (id (data r))) else None
  else Some 0.
Fixpoint history (snapshots:nat->IFF) j :=
  match j with O => [] | S k => fst (snapshots k) :: history snapshots k end.
Definition replay r snapshots j := latest (port r) (fun x => x) 0 (history snapshots j).
Lemma reset d a st after r :
  observed d st -> observed a st -> DutEdge.updates a st after ->
  rd d st 2 = value 1 0 -> PrfEdge.certified r -> old after r = 0.
Proof.
  intros H J U Z0 (L & M & N & _).
  destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ N)) as [B G].
  pose proof (masked_value d st H _ 32 (op (guarded r)) false _ M ltac:(lia) B Z0 G) as P.
  pose proof (width_of _ _ _ M) as W. rewrite (proj1 (typed _ _ H _ _ _ _ W)) in P.
  unfold old,word. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ J U L W ltac:(lia)),P. reflexivity.
Qed.
Lemma edge start env snapshots j r :
  DutTrace.legal start env snapshots (S j) -> PrfEdge.certified r ->
  let st := fst (snapshots j) in
  old (fst (snapshots (S j))) r =
    match port r st with Some x => x | None => old st r end /\
  (j=O -> port r st = Some 0).
Proof.
  intros L C st.
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  assert (R : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ T]. fold st in T.
    unfold flag,word. rewrite T. destruct b;reflexivity. }
  unfold port. rewrite R. destruct b.
  - assert (T:DutTrace.signal (env j) reset_n_id 1 1) by exact (conj Z V).
    split.
    + rewrite (advance _ _ r (running _ _ _ _ L T) C).
      fold st. unfold update. destruct (flag st (id (enable r)));reflexivity.
    + intros ->. destruct L as (m & ins & outs & rows & M & D & O1 & R1 & _ & Q & _).
      pose proof (Retire.unique _ _ _ _ _ T Q) as Bad. discriminate Bad.
  - destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
    split;[exact (reset _ _ _ _ r H J U I C)|reflexivity].
Qed.
Theorem latest_value start env snapshots j r :
  DutTrace.legal start env snapshots (S j) -> PrfEdge.certified r ->
  old (fst (snapshots (S j))) r = replay r snapshots (S j).
Proof.
  intros L C. unfold replay. induction j as [|j IH].
  - destruct (edge _ _ _ _ r L C) as [E I]. rewrite E. cbn [history latest]. rewrite (I eq_refl). reflexivity.
  - rewrite (proj1 (edge _ _ _ _ r L C)). cbn [history latest].
    destruct (port r (fst (snapshots (S j))));[reflexivity|exact (IH (DutEdge.previous _ _ _ _ L))].
Qed.
Local Opaque PrfUpdate.rows.
Definition value_at snapshots j a :=
  if a =? 0 then 0 else nth (Z.to_nat a) (map (fun r => replay r snapshots j) PrfUpdate.rows) 0.
Definition result snapshots j i := value_at snapshots (S j) (Prf.preg (fst (snapshots j)) i).
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  forall i, Prf.result (fst (snapshots j)) (fst (snapshots (S j))) i = result snapshots j i.
Proof.
  intros L i. unfold Prf.result,PrfBank.architectural,PrfBank.read,result,value_at.
  rewrite PrfUpdate.layout.
  assert (E:map (old (fst (snapshots (S j)))) PrfUpdate.rows =
    map (fun r => replay r snapshots (S j)) PrfUpdate.rows).
  { apply map_ext_in. intros r R.
    exact (latest_value _ _ _ _ r L (proj1 (Forall_forall _ _) PrfUpdate.checked _ R)). }
  rewrite E. reflexivity.
Qed.
End PrfHistory.
