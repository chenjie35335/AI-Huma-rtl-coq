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

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepLoadTlbOne HumaDutNpcDeepLoadTlbRows HumaDutNpcDeepLoadTlbMerge
 HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbLane
 HumaDutNpcDeepLoadTlbSv32 HumaDutPtwNextDport HumaDutPtwNext.

From Huma Require Import HumaDutNpcDeepLoadTlbHitWay HumaDutNpcDeepStaTlbMode HumaDutPtwNextDCache
 HumaDutPtwNextDCacheRows HumaDutPtwNextDLayout.
From Huma Require Import HumaDutTrace HumaDutExLoadMux HumaDutNpcDeepLoadTlbCache
 HumaDutNpcDeepLoadTlbResident HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepLoadTlbConsumed
 HumaDutPtwNextDCached HumaDutPtwNextDReady HumaDutPtwNextDrecords HumaDutPtwNextDWrite
 HumaDutPtwNextDrobHistory HumaDutPtwNextAligned HumaDutPtwNextValid HumaDutNpcDeepLoadTlbRecord
 HumaDutWalkNext HumaDutMatchPath HumaDutPtwNextDrob HumaDutStqStaMode.
From Huma Require Import HumaDutNpcDeepStaTlbResident HumaDutNpcDeepStaTlbOne
 HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepStaTlbCache HumaDutNpcDeepStaTlbBitmap
 HumaDutPc HumaDutMatchFtqLogic HumaDutPtwNextTags.
From Huma Require Import HumaDutPipelineDataRequest HumaDutPipelineDataMatch HumaDutPipelineDataVerified
 HumaDutPipelineDataCompare  HumaDutPipelineDataForm HumaDutPipelineDportNonzero
 HumaDutNpcDeepStaTlbChannel HumaDutPtwNextResult HumaDutPtwNextTags HumaDutPtwNextPayload HumaWalkChecker HumaDutPtwNextObserved HumaDutStqWrite HumaDutNpcDeepStaTlbSource.
From Huma Require Import HumaDutPipelineDataTag HumaDutPipelineDataBypassSignals HumaDutPipelineDataBypassConsumed
 HumaDutPipelineDataBypassMatch HumaDutPipelineDataBypassRefill.
Module PipelineDataBypass.
Import PipelineDataMatch PipelineDataBypassConsumed.
Lemma high x:0<=x<2^20 -> StqWrite.cut x 10 10=x/1024.
Proof.
 intro B. unfold StqWrite.cut. rewrite bitSlice_alt by lia. change (x/1024 mod 1024=x/1024).
 apply Z.mod_small. change (0<=x<1048576) in B. split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia.
Qed.
Lemma packet init env s k i (L:DutTrace.legal init env s k) (K:(0<k)%nat) (I:(i<7)%nat):
 let st:=fst(s k) in let c:=chan i in let z:=word st (id (PtwDport.result c)) in
 flag st (id(PtwDport.bypass c))=true -> z<>0 -> PipelineDataBypassSignals.sent st i ->
 exists r a, PtwAligned.consistent z r a /\ a/1024=va st i/1024 /\ (HumaWalkChecker.dut_descend (PtwObserved.pte z)=true -> a mod 1024=va st i mod 1024).
Proof.
 intros st c z B NZ V. unfold z in NZ |- *. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 assert (C:In c PtwDport.channels) by (apply nth_In;exact I).
 assert (E:flag st (id(PtwDport.enabled c))=true).
 { destruct (flag st (id(PtwDport.enabled c))) eqn:A;[reflexivity|].
   destruct (proj1 (Forall_forall _ _) PtwDport.wiring c C) as (P&_&_&_&_&M&O).
   pose proof (tap_bit _ _ H _ _ _ P) as X. rewrite A in X.
   exfalso. apply NZ. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ 0 O
     ltac:(lia) X (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M)) ltac:(split;[lia|reflexivity]))). }
 destruct k as [|t];[lia|].
 assert (R:PtwDCached.route s c (S t) t).
 { unfold PtwDCached.route. cbv zeta. fold st. rewrite B. lia. }
 pose proof (PtwDReady.from_port _ _ _ _ _ _ L C R) as Ready.
 pose proof (PtwAligned.aligned _ _ _ _ false L Ready) as Aligned.
 unfold st. rewrite (PtwDCached.delivered _ _ _ _ _ _ L C E R).
 exists (PtwTags.stored_r (fst(s(S t))) false),(word (fst(s(S t))) 271558). split;[exact Aligned|].
 destruct (PipelineDataBypassMatch.origin _ _ _ H U I V B) as [D|D].
 2:{ fold st. rewrite D. auto. }
 destruct (PipelineDataBypassRefill.valid _ _ H U i I D) as [Hi Lo].
 split.
 - pose proof (proj2 (proj2 (PipelineDataTag.match_pin i I))) as P.
   unfold va in Hi. rewrite (high _ (proj1 (PhysicalPc.get d _ H 271558 20 874 306 ltac:(vm_compute;auto)))),
      (high _ (proj1 (good_tap _ _ H 20 _ ltac:(lia) P))) in Hi. exact Hi.
 - intro Child.
   assert (Z0:word (fst(s(S t))) 271553=0).
   { destruct (PtwResult.response_spec _ _ _ _ false L Ready) as [(_&_&_&_&R0)|(_&_&_&_&R0)];[exact R0|].
     unfold PtwResult.upper in R0. rewrite (proj1 (proj2 (proj2 Aligned))),Child in R0. exact R0. }
   specialize (Lo Z0). rewrite !StqWrite.cut_zero in Lo by lia. exact Lo.
Qed.
End PipelineDataBypass.

