From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchFtqLogic HumaDutStqWrite.

From Huma Require Import HumaDutGprPermitTree.

From Huma Require Import HumaDutGprPermitPins HumaDutGprPermit.
Import GprPermitTree GprPermitFast.

From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.

From Huma Require Import HumaDutGprPositiveFields.

From Huma Require Import HumaDutCsrPathIqFpMask HumaDutGprPermit.
From Huma Require Import HumaDutGprPositiveFlow.
Module StqFastTypeQBWakeCsrDest.
Import GprPositiveFlow MatchDecodeBus CsrPathIqFpMask.
Lemma allowed6 i : (i<8)%nat -> safe 6 (enhanced i)=true.
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma circuit i : (i<8)%nat ->
 drives (GprPositivePins.suppress (GprPositivePins.port i)) 1 (VExprBinOp VBinBAnd (tap_expr 1 (t (root (enhanced i)) 7 6)) (op (GprPermitTree.valid (GprPermitPins.port i)))).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Lemma zero d st i:observed d st -> (i<8)%nat -> word st (raw Fp i)=0.
Proof.
 intros H I. 
 destruct (CsrPathIqFpMask.vector d st H 6 ltac:(lia) _ _ (wired _ I) (allowed6 _ I)) as (z & G & Z).
 rewrite <- (MatchFtqBus.same _ _ _ _ _ G) in Z.
 pose proof (GprPositiveBit.tap d st H _ 7 6 false (GprPositiveFields.fp_w _ (wired _ I)) ltac:(lia) ltac:(lia) Z) as ZERO.
 destruct (GprPermitPins.each _ I) as (_&V&_).
 pose proof (tap_bit _ _ H _ _ _ V) as T.
 assert (Q:PhysicalGuard.read d st (raw Fp i) false).
 { apply (compute _ _ H _ _ _ _ _ _ (circuit _ I)).
   unfold ev,RV.resize,RV.cast,op,node in *. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in T.
   rewrite ZERO,T. destruct (flag _ _);reflexivity. }
 unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ Q)). reflexivity.
Qed.
Theorem clear init env s p i : DutTrace.legal init env s p -> (i<8)%nat ->
 wb Fp (fst(s p)) i=0.
Proof.
 intros L I.
 assert (D:forall q,DutTrace.legal init env s (S q) -> db Fp (fst(s(S q))) i=0).
 { induction q;intro M;rewrite (latchD _ _ _ _ _ Fp M I).
   - now rewrite (GprPermit.reset0 _ _ _ _ M).
   - pose proof (DutEdge.previous _ _ _ _ M) as U.
     destruct (powered _);[|reflexivity]. destruct (take_decode _);[|exact (IHq U)].
     destruct (Frame.at_edge _ _ _ _ U) as [d H].
     change (StqWrite.cut (word (fst(s(S q))) (raw Fp i)) 0 1=0). now rewrite (zero _ _ _ H I). }
 induction p;rewrite (dispatch _ _ _ _ _ Fp L I).
 - now rewrite (GprPermit.reset0 _ _ _ _ L).
 - destruct (powered _);[|reflexivity]. destruct (take_rename _);[exact (D _ L)|].
   rewrite (latchR _ _ _ _ _ Fp L I). exact (IHp (DutEdge.previous _ _ _ _ L)).
Qed.
End StqFastTypeQBWakeCsrDest.
