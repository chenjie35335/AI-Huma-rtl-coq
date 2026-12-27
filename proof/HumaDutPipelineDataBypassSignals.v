From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
From Huma Require Import HumaDutPipelineDataTag.
From Huma Require Import HumaDutPipelineDataBit HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutStq.
From Huma Require Import HumaDutPipelineDataMatch HumaDutPipelineDataHeight HumaDutPipelineDataChain HumaDutPtwNextDport HumaDutPtwNextDFlow HumaDutNpcDeepLoadTlbChannel.
From Huma Require Import HumaDutPipelineDataVerified HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbCompete.
From Huma Require Import HumaDutPipelineDataBypassFire HumaDutNpcDeepStaTlbMux.
Module PipelineDataBypassSignals.
Import PipelineDataBypassFire PipelineDataBypassConsumed.
Definition sent st i:=if Nat.ltb i 4 then NpcDeepStaTlbLdGate.sent st (14+i) else NpcDeepStaTlbCompete.request st (i-4).
Definition land x a b:=drives x 1 (VExprBinOp VBinLAnd (op a) (op b)).
Definition pins i:=let r:=row i in
 drives (fire r) 1 (VExprBinOp VBinLOr (op (succ r)) (op (fail r))) /\
 atwidth (req r) 1 /\ land (succ r) (req r) (go1 r) /\ land (fail r) (req r) (bad1 r) /\
 atwidth (cover1 r) 1 /\
 (if Nat.ltb i 4 then land (go1 r) (cover1 r) (ok r) /\ land (bad1 r) (cover1 r) (pf r)
  else go1 r=ok r /\ bad1 r=pf r) /\
 drives (ok r) 1 (VExprBinOp VBinEq (NativeStore.join 2 1 (op (hi r)) (op (lo r))) (RV.lit 2 1)) /\
 drives (pf r) 1 (VExprBinOp VBinEq (NativeStore.join 2 1 (op (hi r)) (op (lo r))) (RV.lit 2 2)) /\
 atwidth (hi r) 1 /\ atwidth (lo r) 1.
Lemma wiring i:(i<7)%nat -> pins i /\ (forall st,sent st i -> flag st (id (fire (row i)))=true).
Proof. intro I. do 7 (destruct i;[split;[vm_compute;repeat constructor|auto]|]);lia. Qed.
Lemma any d st i (H:observed d st) (I:(i<7)%nat) (V:sent st i) :
 flag st (id (hi (row i)))=true \/ flag st (id (lo (row i)))=true.
Proof.
 destruct (wiring _ I) as [W T]. specialize (T _ V).
 destruct W as (Y&A&S&F&C&D&E&G&X&Z).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ E)) as R.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ G)) as P.
 set (r:=row i) in *.
 assert (B:flag st (id (ok r))=true \/ flag st (id (pf r))=true).
 { pose proof (tap_bit _ _ H _ _ _ A) as M.
   destruct (Nat.ltb i 4) eqn:J.
   - destruct D as [L N]. pose proof (tap_bit _ _ H _ _ _ C) as W.
     rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ Y
       (PtwNext.land _ _ H _ _ _ _ _ _ _ S M (PtwNext.land _ _ H _ _ _ _ _ _ _ L W R))
       (PtwNext.land _ _ H _ _ _ _ _ _ _ F M (PtwNext.land _ _ H _ _ _ _ _ _ _ N W P)))) in T.
     rewrite orb_true_iff,!andb_true_iff in T. tauto.
   - destruct D as [L N]. rewrite <-L in R. rewrite <-N in P.
     rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ Y
       (PtwNext.land _ _ H _ _ _ _ _ _ _ S M R) (PtwNext.land _ _ H _ _ _ _ _ _ _ F M P))) in T.
     rewrite L,N,orb_true_iff,!andb_true_iff in T. tauto. }
 destruct B as [B|B];[right;exact (NpcDeepStaTlbMux.low _ _ H _ _ _ E X Z B)|left].
 pose proof (tap_bit _ _ H _ _ _ X) as U. pose proof (tap_bit _ _ H _ _ _ Z) as W.
 assert (A0:PhysicalGuard.read d st (id (pf r)) (flag st (id (hi r)) && negb (flag st (id (lo r))))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
   unfold ev,op,node,NativeStore.join,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read,rd in U,W. rewrite U,W.
   destruct (flag st (id (hi r))),(flag st (id (lo r)));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ A0) in B. exact (proj1 (andb_prop _ _ B)).
Qed.
End PipelineDataBypassSignals.
