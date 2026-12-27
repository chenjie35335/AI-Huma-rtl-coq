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
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutExMulStep HumaDutExMulInsert HumaDutExMulReady HumaDutExMulComplete HumaDutExMulAccept HumaDutExMulIdle HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldDrain2 HumaDutStqFastTypeQBHeldCarry2 HumaDutStqFastTypeQBHeldPush2 HumaDutStqFastTypeQBHeldFeedback.
Module StqFastTypeQBHeldMul2.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.
Import ExMulInsert.

Import StqFastTypeQBHeldDrain2 StqFastTypeQBHeldFirst.
Definition invariant st:=good st /\ (flag st 52825=true -> flag st 52840=true -> word st 236957=0).
Lemma advance st after :
 PrfEdge.timing st after -> (exists b,observed b after) -> invariant st ->
 invariant after /\ (flag st 52840=true -> flag st 56756=true -> word after 236957=0).
Proof.
 intros T O [G P]. pose proof T as (d&j&H&_&R&J&U).
 destruct (StqFastTypeQBHeldDrain2.clear _ _ H G) as [K B].
 destruct (StqFastTypeQBHeldPush2.step _ _ H R K) as [Q X].
 pose proof ExMulReady.table2 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ J U _ _ _ C) as F.
 change (word after 236957=word st 324039) in F. rewrite X in F.
 assert (A:flag st 52840=true -> flag st 56756=true -> word after 236957=0).
 { intros Y D. rewrite F. destruct (flag st 56765) eqn:Z;[|reflexivity].
   pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 56765 325 115) (ReadZero.L 52825 296 97) (ReadZero.L 56764 322 696)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Z)) as M.
   specialize (P M Y). rewrite (B D) in P. discriminate. }
 split;[split|exact A].
 - unfold good. destruct (flag st 56765) eqn:Z;[right;split;[exact F|]|now left].
   pose proof (ExMulAccept.push0 d st H ExMulAccept.p2 (or_intror eq_refl)
      ExMulAccept.valid2 Z K) as I.
   exact (proj2 (ExMulReady.started st after ExMulReady.p2 T ExMulReady.table2 valid20
      (ExMulReady.fresh_bit (word st 324233) (word st 236764) (word st 236781) (word st 236763) (word st 52826)) I)).
 - intros M Y. destruct (StqFastTypeQBHeldCarry2.carry _ _ T Q M Y O). auto.
Qed.
Theorem maintained init env s t :
 DutTrace.legal init env s t -> (0<t)%nat -> invariant (fst (s t)).
Proof.
 induction t as [|t IH];[lia|]. intros L N.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [R|[T R]].
 - pose proof (StqFastTypeQBHeldFirst.reset _ _ _ _ _ L R ExMulReady.table2) as X.
   split;[now left|exact (fun _ _ => X)].
 - exact (proj1 (advance _ _ (PrfEdge.running _ _ _ _ L R)
     (Frame.at_edge _ _ _ _ L) (IH P T))).
Qed.
Theorem free init env s t :
 DutTrace.legal init env s (S t) -> DutTrace.signal (env t) reset_n_id 1 1 ->
 flag (fst(s t)) 52840=true -> flag (fst(s t)) 56756=true -> flag (fst(s(S t))) 56756=false.
Proof.
 intros L R Y D. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [J|[B _]].
 { discriminate (Retire.unique _ _ _ _ _ R J). }
 destruct (advance _ _ (PrfEdge.running _ _ _ _ L R)
     (Frame.at_edge _ _ _ _ L) (maintained _ _ _ _ P B)) as [[G _] T].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (flag (fst(s(S t))) 56756) eqn:Z;[|reflexivity].
 pose proof (proj2 (StqFastTypeQBHeldDrain2.clear _ _ H G) Z).
 specialize (T Y D). congruence.
Qed.
End StqFastTypeQBHeldMul2.
