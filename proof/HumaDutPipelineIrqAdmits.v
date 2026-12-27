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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic HumaDutIrqTarget HumaDutTrapPriority HumaDutWbBase.
From Huma Require Import HumaCsr HumaCsrChecker HumaDutCauseCode HumaDutIrqEnabled
  HumaDutIrqAllow HumaDutIrqCandidates HumaDutIrqPack HumaDutIrqDeleg HumaDutEdge.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutIrqSources HumaDutIrqWinner HumaDutIrqWindow HumaDutIrqRoute
 HumaDutPriority HumaDutModeRef HumaDutIrqVector HumaDutInterrupt HumaDutCsrEvent.
From Huma Require Import HumaDutIrqExact HumaDutTrapNextAdmits HumaDutTrapNextIrq HumaDutIrqAllow.
Module PipelineIrqAdmits.
Import TrapNextAdmits TrapNextIrq.
(* IRQ-ROUTE.  The RV32 DUT has no route to M for enabled but
   undelegated SSIP/STIP/SEIP.  On a non-interrupting retirement,
   these bits are exactly the residual reference-only requests. *)
Definition request_m mode status pending enable delegation :=
 (negb (mode =? 3) || Z.testbit status 3) &&
 ((Z.testbit pending 1 && Z.testbit enable 1 && negb (Z.testbit delegation 1)) ||
  (Z.testbit pending 5 && Z.testbit enable 5 && negb (Z.testbit delegation 5)) ||
  (Z.testbit pending 9 && Z.testbit enable 9 && negb (Z.testbit delegation 9))).
Definition request st:=request_m (Bus.word st 235493) (Bus.word st 235490)
 (Bus.word st 235487) (Bus.word st 235486) (Bus.word st 235491).
Definition missed st:=request st=true /\ IrqWinner.incoming st=false.
Lemma trigger st: any (IrqSources.u st)=request st.
Proof.
 rewrite bad. unfold IrqAllow.gm,HumaCsrChecker.global_m,HumaCsrChecker.candidate_bit.
 rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Theorem exact st: IrqWinner.admits st <-> ~missed st.
Proof.
 unfold IrqWinner.admits,missed. rewrite trigger.
 destruct (request st),(IrqWinner.incoming st);intuition discriminate.
Qed.
Theorem ordinary init env s j i :
 DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in Priority.event (env j) (env (S j)) old i ->
 CsrIrq.taken old=false -> (IrqWinner.admits old <-> request old=false).
Proof.
 intros L old E N. rewrite exact. unfold missed.
 pose proof (proj1 (IrqExact.samples _ _ _ _ _ L E)) as X. fold old in X. rewrite <-X,N.
 destruct (request old);intuition discriminate.
Qed.
Theorem reference_only init env s j i :
 DutTrace.legal init env s (S j) ->
 let old:=fst(s j) in Priority.event (env j) (env (S j)) old i ->
 (missed old <-> CsrIrq.taken old=false /\ PhysicalEvent.raised (CsrIrq.cause (fst(s(S j))))=true).
Proof.
 intros L old E.
 pose proof (IrqExact.presence_iff _ _ _ _ _ L E) as D. rewrite exact in D.
 pose proof (proj1 (IrqExact.samples _ _ _ _ _ L E)) as X. fold old in D,X.
 destruct (CsrIrq.taken old) eqn:T.
 - unfold missed. rewrite <-X. intuition discriminate.
 - unfold missed in *. rewrite <-X in *.
   destruct (request old),(PhysicalEvent.raised (CsrIrq.cause (fst(s(S j)))));intuition discriminate.
Qed.
Example ssip : request_m 3 8 2 0xaaa 0=true.
Proof. reflexivity. Qed.
End PipelineIrqAdmits.
