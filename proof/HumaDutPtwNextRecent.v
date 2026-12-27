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
From Huma Require Import HumaDutPtwNextLayout HumaDutMatchDiagTrace HumaDutMatchFtqEdge.
Import PtwLayout StqWrite.
From Huma Require Import HumaDutPtwNextWrite HumaDutPtwNextRows.
Module PtwRecent.
Import PtwLayout PtwWrite.
Definition last_write (snaps:nat->IFF) k q t :=
  (0<t<k)%nat /\ write (fst (snaps t)) q=true /\
  (forall j, (t<j<k)%nat -> write (fst (snaps j)) q=false).
Theorem remembered start env snaps k q t :
  DutTrace.legal start env snaps k -> In q ways -> last_write snaps k q t ->
  read (fst (snaps k)) q=PtwAligned.packet (fst (snaps t)) true.
Proof.
  intros L I. induction k as [|k IH];intros (T & W & No);[lia|].
  rewrite (PtwWrite.step _ _ _ _ _ L I).
  destruct (Nat.eq_dec k t) as [->|D];[now rewrite W|].
  rewrite No by lia. apply (IH (DutEdge.previous _ _ _ _ L)).
  split;[lia|]. split;[exact W|]. intros;apply No;lia.
Qed.
Definition cached (snaps:nat->IFF) k q t :=
  let st:=fst (snaps k) in flag st 177151=true /\ flag st 177152=false /\
    PtwRows.hit st=Some q /\ last_write snaps k q t.
Theorem carried start env snaps k q t :
  DutTrace.legal start env snaps k -> cached snaps k q t ->
  word (fst (snaps k)) 329497=PtwAligned.packet (fst (snaps t)) true.
Proof.
  intros L (X & Y & Q & R). rewrite (PtwRows.cached _ _ _ _ L X Y),Q.
  exact (remembered _ _ _ _ _ _ L (selected_in _ _ _ Q) R).
Qed.
End PtwRecent.
