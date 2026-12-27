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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutCsrPathWrite HumaDutIrqBits HumaDutReadZero.
Module CsrPathInject.
Import StatusBits IrqPack CsrPathWrite.
Local Open Scope Z_scope.
Definition on_edge pins st := machine st || supervisor st || flag pins 4 || flag pins 6 || flag pins 8.
Definition override pins x en src p := if flag pins en then flag pins src else Z.testbit x p.
Definition layout x ext sup tim :=
 parts (parts (field x 12 20) (parts (Z.b2z ext) (field x 10 1) 1 1) 20 2)
   (parts (parts (Z.b2z sup) (field x 8 1) 1 1) (parts (Z.b2z tim) (field x 0 7) 1 7) 2 8) 22 10.
Definition inject pins x :=
 layout x (override pins x 4 3 11) (override pins x 6 5 9) (override pins x 8 7 7).
Definition drive pins st x :=
 if on_edge pins st then inject pins (pending st x) else x.
Definition row :=
 join 32 10 (join 22 2 (slice 323663 12 20) (join 2 1 (node 323662) (slice 323663 10 1)))
   (join 10 8 (join 2 1 (node 323661) (slice 323663 8 1))
    (join 8 7 (node 323660) (slice 323663 0 7))).
Section Circuit.
Variables d st pins:State.
Hypothesis H:observed d st.
Hypothesis I:forall p n e, row_at inputs p n=Some e -> rd d st (RV.lhs e)=sfind (RV.lhs e) pins.
Hypothesis D:forall p n e, row_at inputs p n=Some e -> DutTrace.defined pins e.
Local Notation G:=(good d st 32).
Local Notation B:=(PhysicalGuard.read d st).
Lemma override_pin k n en e src f p :
 row_at inputs 0 e=Some (RV.Eqn en 1 false None (RV.resize 1 (RV.lit 1 0))) ->
 row_at inputs 0 f=Some (RV.Eqn src 1 false None (RV.resize 1 (RV.lit 1 0))) ->
 row_at cells 339 n=Some (assignment k 1 (VExprCond (node en) (node src) (single 323663 32 334 21 p))) ->
 0<=p<32 -> B k (override pins (word st 323663) en src p).
Proof.
 intros U V Y P.
 pose proof (Seip.input_bit d st pins en e U I D) as A.
 pose proof (Seip.input_bit d st pins src f V I D) as C.
 pose proof (one d st H 323663 32 334 21 p ltac:(vm_compute;auto) P ltac:(lia)) as X.
 apply (compute _ _ H _ _ _ _ _ _ Y).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite X.
 unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read,rd in A,C. rewrite A,C.
 unfold IrqBits.piece,override. destruct (flag pins en),(flag pins src),(Z.testbit (word st 323663) p);reflexivity.
Qed.
Lemma placed : G row (inject pins (word st 323663)).
Proof.
 pose proof (override_pin 323662 181 4 3 3 2 11 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
 pose proof (override_pin 323661 180 6 5 5 4 9 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as Y.
 pose proof (override_pin 323660 179 8 7 7 6 7 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as T.
 unfold row,inject,layout. split;[apply (StatusBits.bound _ _ 22 10);lia|].
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
    refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ _ = value _ (field _ ?i ?n) =>
    exact (proj2 (slice_good d st H 323663 i n 334 21 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia) ltac:(lia)))
 | |- ev _ _ _ = value _ _ => first [exact X|exact Y|exact T]
 end.
Qed.
Lemma gated : B 57358 (on_edge pins st).
Proof.
 destruct (gates d st H) as [M S].
 pose proof (gate_or d st H 57346 309 68 57275 57308 _ _ ltac:(vm_compute;reflexivity) M S) as G0.
 assert (J:B 57355 (machine st || supervisor st)).
 { apply (compute _ _ H 57355 1 316 23 (VExprBinOp VBinBOr (RV.lit 1 0) (node 57346)) _
    ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in G0.
   rewrite G0. destruct (machine st || supervisor st);reflexivity. }
 pose proof (gate_or d st H 57356 322 729 57355 4 _ _ ltac:(vm_compute;reflexivity) J
  (Seip.input_bit d st pins 4 3 ltac:(vm_compute;reflexivity) I D)) as E.
 pose proof (gate_or d st H 57357 325 177 57356 6 _ _ ltac:(vm_compute;reflexivity) E
  (Seip.input_bit d st pins 6 5 ltac:(vm_compute;reflexivity) I D)) as F.
 exact (gate_or d st H 57358 329 459 57357 8 _ _ ltac:(vm_compute;reflexivity) F
  (Seip.input_bit d st pins 8 7 ltac:(vm_compute;reflexivity) I D)).
Qed.
End Circuit.
End CsrPathInject.
