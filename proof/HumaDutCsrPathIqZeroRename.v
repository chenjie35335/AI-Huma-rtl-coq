From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero Select.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutStateNextFresh HumaDutStateNextInput.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutMoveTree.
From Huma Require Import HumaDutSpecZero HumaDutSpecMap.
From Huma Require Import HumaDutMoveSample.

From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathIqRawPins HumaDutSpecMap HumaDutMoveTree.
From Huma Require Import HumaDutCsrPathIqRawChoose HumaDutCsrPathIqRs1 HumaDutCsrPathWawProducer
 HumaDutSpecZero HumaDutSpecZeroTrace HumaDutCsrPathFreeOffer HumaDutCsrPathFreeReq
 HumaDutGprPermitFlow HumaDutGprPositiveFlow HumaDutMoveLatch HumaDutMoveFlow HumaDutMoveSample
 HumaDutStateNextInput.
Module CsrPathIqZeroRename.
Import CsrPathIqRawPins.
Lemma wired i:(i<7)%nat -> id (SpecZero.invfp (SpecZero.port i))=id (CsrPathFreeReq.not_fp i).
Proof. do 7 (destruct i;[intro;reflexivity|]);lia. Qed.
Lemma producer init env s j i:
 DutTrace.legal init env s (S j) -> (i<7)%nat -> let st:=fst(s(S j)) in
 flag st (id (CsrPathWawPins.producer i))=true -> word st (id (SpecMap.dest i))<>0.
Proof.
 intros L J st X Y. assert (I:(i<8)%nat) by lia.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (SpecZero.checked i I) as (_&_&F&_&B&C&P&XV&V).
 pose proof (tap_bit d st H _ _ _ B) as E. pose proof (tap_bit d st H _ _ _ C) as Z.
 pose proof (SpecZero.invert_fp _ _ _ H F C) as Q. rewrite (wired _ J) in Q.
 destruct (CsrPathWawProducer.valid i J) as [M [N _]].
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ M ltac:(rewrite <-P;exact E) Q) as R.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ (CsrPathFreeOffer.active st i) _ N
    (CsrPathFreeOffer.index _ _ _ H I) R) as S0.
 rewrite (ReadRoute.bit_value _ _ _ _ S0),!andb_true_iff,negb_true_iff in X.
 destruct X as [_ [U W]].
 pose proof (SpecZero.decoded _ _ _ _ _ L I) as K.
 change (SpecZero.safe (MatchExtract.cut (word st (GprPositiveFlow.dec GprPositiveFlow.Rd i)) 0 6)
    (MatchExtract.cut (word st (GprPositiveFlow.dec GprPositiveFlow.Fp i)) 0 1)
    (MatchExtract.cut (word st (GprPermitFlow.dec i)) 0 1)) in K.
 unfold MatchExtract.cut in K. rewrite <-P,<-XV,<-V,!StqWrite.cut_zero,
    (SpecZero.one _ _ _ _ E),(SpecZero.one _ _ _ _ Z),U,W,Y in K by lia.
 exact (K eq_refl eq_refl eq_refl).
Qed.
Lemma layout i:(i<8)%nat ->
 id (w i 0)=CsrPathIqRs1.raw i /\ id (w i 5)=id (StateNextFresh.alias_key (StateNextFresh.port i)) /\
 atwidth (w i 1) 1 /\ atwidth (w i 4) 7 /\ atwidth (w i 5) 7.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Theorem zero init env s j i:
 DutTrace.legal init env s (S j) -> (i<8)%nat -> let st:=fst(s(S j)) in
 MoveFlow.db st i=0 -> CsrPathIqRs1.db st i=0.
Proof.
 intros L I st X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
 pose proof (Capture.capture _ _ _ G U _ _ _ (MoveSample.addrff _ I)) as Addr.
 change (word st (id (MoveTree.addr i))=MoveSample.key_at (fst(s j)) i) in Addr.
 unfold st in X. rewrite (MoveLatch.bits _ _ _ _ _ L I) in X.
 assert (F:flag st (id (control i))=false).
 { destruct (flag st (id (control i))) eqn:A;[|reflexivity].
   destruct (CsrPathIqRawChoose.select _ _ H _ I A) as (h&J&R&B).
   exfalso. apply (producer _ _ _ _ h L ltac:(lia) R). symmetry. exact (eq_trans (eq_sym (eq_trans Addr X)) B). }
 assert (V:StateNextInput.bypass st i=0).
 { unfold st. rewrite (MoveSample.lookup _ _ _ _ _ L I ltac:(rewrite X;lia)),X.
   apply (SpecZeroTrace.selected _ _ _ _ (DutEdge.previous _ _ _ _ L)). destruct j;[now left|right].
   exact (SpecZeroTrace.maintained _ _ _ _ (DutEdge.previous _ _ _ _ L)). }
 destruct (layout _ I) as (D&E&J&K&T). destruct (wires _ I) as (Out&Inr&Any&_).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ Any)) as W. rewrite F in W.
 pose proof (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ Inr ltac:(lia) W
  (PhysicalPc.get _ _ H _ _ _ _ K) (PhysicalPc.get _ _ H _ _ _ _ T)) as M.
 change (good d st 7 (op (w i 2)) (word st (id (w i 5)))) in M. rewrite E in M.
 unfold StateNextInput.bypass in V. rewrite V in M.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ 0 _ Out
   ltac:(lia) (tap_bit _ _ H _ _ _ J) ltac:(split;[lia|reflexivity]) M)) as Y.
 change (StqWrite.cut (word st (CsrPathIqRs1.raw i)) 0 7=0). rewrite <-D,Y. destruct (flag st (id (w i 1))); reflexivity.
Qed.
End CsrPathIqZeroRename.
