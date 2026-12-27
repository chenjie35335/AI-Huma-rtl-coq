From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextCache.
Import PtwCache.
From Huma Require Import HumaDutPtwNextWays HumaDutPtwNextArray HumaDutPtwNextMask
  HumaDutCapture HumaDutArbBus HumaDutStqWrite.
Import PtwWays PtwArray.
From Huma Require Import HumaDutNpcNextCache HumaDutExAluDecoderCheck HumaDutTapCheck.
Module PtwLayout.
Definition offset q := PtwMask.start (PtwCache.idx q).
Definition target q := Tap (id (PtwCache.ff q)) 130 None (page (PtwCache.ff q)) (ReadZero.idx (PtwCache.ff q)).
Definition source q := Tap 329514 8320 (Some (offset q)) 403 409.
Definition layout q :=
  0<=PtwCache.idx q<64 /\
  ArbBus.field entries (offset q) 130 = Some (Some (target q)) /\
  ArbBus.field fan (offset q) 130 = Some (Some (Tap 232810 130 None 846 844)) /\
  Capture.ff 130 (target q) (source q).
Fixpoint all xs :=
  match xs with []=>True | q::t=>layout q /\ all t end.
Definition driver c q :=
  match NpcNextCache.lookup c (PtwCache.ff q) with
  | Some (RV.Eqn k w true None x) =>
    (k=?id (PtwCache.ff q)) && (w=?130) &&
    ExAluDecoderCheck.same x (RV.resize 130 (Capture.rhs 130 (source q)))
  | _ => false end.
Lemma driver_ok c (C:NpcNextCache.coherent c cells) q :
  driver c q=true ->
  row_at cells (Bus.page (target q)) (Bus.index (target q)) =
    Some (RV.Eqn (key (target q)) 130 true None (RV.resize 130 (Capture.rhs 130 (source q)))).
Proof.
  unfold driver. destruct (NpcNextCache.lookup c (PtwCache.ff q)) as [[k w [] [a|] x]|] eqn:E;
    try discriminate.
  unfold target. cbn [Bus.page Bus.index key].
  rewrite (C _ _ _ E), !andb_true_iff,!Z.eqb_eq.
  intros [[-> ->] H]. rewrite (ExAluDecoderCheck.sound _ _ H). reflexivity.
Qed.
Definition verify c q :=
  (0<=?PtwCache.idx q) && (PtwCache.idx q<?64) &&
  TapCheck.placed entries (offset q) 130 (target q) &&
  TapCheck.placed fan (offset q) 130 (Tap 232810 130 None 846 844) &&
  driver c q.
Lemma verify_ok c xs :
  NpcNextCache.coherent c cells -> located 403 409 329514 8320 ->
  forallb (verify c) xs=true -> all xs.
Proof.
  intros C V. induction xs as [|q xs IH];[intros;exact I|].
  cbn [forallb all]. rewrite andb_true_iff. intros [A B]. split;[|exact (IH B)].
  unfold verify in A. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt in A.
  destruct A as [[[[I J] T] F] D].
  split;[lia|]. split;[exact (TapCheck.placement _ _ _ _ T)|].
  split;[exact (TapCheck.placement _ _ _ _ F)|]. unfold Capture.ff.
  split;[reflexivity|]. split;[lia|]. split;[|exact (driver_ok _ C _ D)].
  split;[exact V|].
  change (0<=offset q /\ offset q+130<=8320 /\ 8320<2^32).
  unfold offset,PtwMask.start. lia.
Qed.
Lemma cert : all ways.
Proof.
  refine (verify_ok _ _ (NpcNextCache.cache_ok
    (List.repeat false 847 ++ [true;true]) cells) _ _).
  - vm_compute;auto.
  - vm_compute;reflexivity.
Qed.
Lemma member q : In q ways -> layout q.
Proof.
  assert (A:forall xs,all xs -> In q xs -> layout q).
  { induction xs as [|h t IH];intros C K;[contradiction|].
    destruct K as [<-|K];[exact (proj1 C)|exact (IH (proj2 C) K)]. }
  exact (A ways cert).
Qed.
Lemma selected_in st xs q : selected st xs=Some q -> In q xs.
Proof.
  induction xs as [|h t IH];[discriminate|].
  cbn [selected]. destruct (pick st 1 (PtwCache.mask h) =? 1).
  - intro K. injection K as <-. left. reflexivity.
  - intro K. right. exact (IH K).
Qed.
End PtwLayout.
