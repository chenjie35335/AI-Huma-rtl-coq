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
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
Module PtwSelectCheck.
Import PtwSelect.
Lemma table :
  correct 0 (lane 0) /\
  correct 1 (lane 1) /\
  correct 2 (lane 2) /\
  correct 3 (lane 3) /\
  correct 4 (lane 4) /\
  correct 5 (lane 5) /\
  correct 6 (lane 6) /\
  correct 7 (lane 7) /\
  correct 8 (lane 8) /\
  correct 9 (lane 9).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma check n : (n<10)%nat -> correct n (lane n).
Proof.
  destruct table as (A & B & C & D & E & F & G & H & I & J).
  do 10 (destruct n;[intro;assumption|]);lia.
Qed.
End PtwSelectCheck.
