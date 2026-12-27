From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
From Huma Require Import HumaDutPtwNextLineCheck.
Module PtwLineCheck2.
Import PtwLineCheck.
Lemma block :  checks 32 /\
 checks 33 /\
 checks 34 /\
 checks 35 /\
 checks 36 /\
 checks 37 /\
 checks 38 /\
 checks 39 /\
 checks 40 /\
 checks 41 /\
 checks 42 /\
 checks 43 /\
 checks 44 /\
 checks 45 /\
 checks 46 /\
 checks 47.
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PtwLineCheck2.
