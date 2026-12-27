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
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutReadLanes HumaDutLoadCore.
From Huma Require Import HumaDutCapture HumaDutCapture1 HumaDutDestTrace.
Module StqDataGate.
Import Bus ReadZero.
Record gate := Gate { prior : link; eqrd : link; update : link; next : link }.
Definition enable h := L (234212+Z.of_nat h) 847 (890+h).
Definition addr h := L (234204+Z.of_nat h) 847 (882+h).
Definition payload h := PrfPort.data (Prf.lane h).
Definition eq5 h r := VExprBinOp VBinEq (op (addr h)) (RV.lit 5 r).
Definition cert h r g :=
  atwidth (prior g) 32 /\
  drives (eqrd g) 1 (eq5 h r) /\
  drives (update g) 1 (la (op (enable h)) (op (eqrd g))) /\
  drives (next g) 32 (VExprCond (op (update g)) (op (payload h)) (op (prior g))).
Definition valid h r g := cert h r g /\ forall st,
  ReadLanes.bank_read st h r = word st (id (prior g)) /\
  ReadLanes.bank_read st (S h) r = word st (id (next g)).
End StqDataGate.
