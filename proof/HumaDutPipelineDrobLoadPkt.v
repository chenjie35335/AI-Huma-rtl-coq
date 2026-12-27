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

From Huma Require Import HumaDutReadRoute HumaDutStqWrite HumaDutStqStaBare HumaDutStqStaRequest
 HumaDutStqStaResult.
Import StqStaRequest StqStaBare.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepLoadTlbPack HumaDutNpcDeepLoadTlbLane.
Import NpcDeepLoadTlbPack.

From Huma Require Import HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepLoadTlbPort.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbPort.

From Huma Require Import HumaDutNpcDeepLoadTlbConsumed HumaDutPtwNextDport HumaDutPtwNextAligned HumaDutArbKill HumaDutPtwNext.
From Huma Require Import HumaDutPipelineLoadPaMode.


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
From Huma Require Import HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbCache HumaDutNpcDeepLoadTlbHitWay
 HumaDutPipelineLoadPaWire HumaDutStqStaTrRows HumaDutStq HumaDutPipelineDrobPulse HumaDutPipelineDrobLoadFlow HumaDutPtwNextDPaths HumaDutPtwNextDChoice HumaDutNpcDeepStaTlbSv32.
Module PipelineDrobLoadPkt.
Import NpcDeepLoadTlbConsumed NpcDeepLoadTlbLane NpcDeepLoadTlbPort NpcDeepLoadTlbChannel NpcDeepLoadTlbCache NpcDeepLoadTlbOne.
Notation pulse := PipelineDrobPulse.row.
Definition position (i:nat):=i.
Definition start i:=PipelineLoadPaMode.f (PipelineLoadPaMode.row (path_at i)).
Lemma mapping i:(i<4)%nat -> let p:=pulse (position i) in let r:=wires i in
 id(PipelineDrobPulse.hit p)=id(PipelineLoadPaWire.valid(path_at i)) /\
 id(PipelineDrobPulse.a p)=id(start i) /\ id(PipelineDrobPulse.off p)=id(off r) /\
 id(PipelineDrobPulse.nc p)=id(noncanon r) /\ id(PipelineDrobPulse.code p)=id(code r).
Proof. do 4 (destruct i;[intro;repeat split;reflexivity|]);lia. Qed.
Lemma live_port d st i:observed d st -> routed d st -> (i<4)%nat ->
 StqStaMode.direct st=false -> flag st (id (PipelineDrobPulse.fire (pulse (position i))))=true ->
 flag st (id(PtwDport.enabled(channel i)))=true /\
 (cached st i=false -> flag st (id(consumed i))=true).
Proof.
 intros H U I M F. assert (Mode:NpcDeepStaTlbMode.direct st=false) by (rewrite NpcDeepStaTlbSv32.mode;exact M).
 pose proof (PipelineDrobPulse.pulse _ _ (position i) H U ltac:(unfold position;lia) M F) as P.
 destruct (mapping _ I) as (Hit&Act&Off&Nc&Code).
 rewrite Hit,Act,Off,Nc,Code in P.
 destruct P as [V|(A0&B0&C0&D0)].
 - assert (W:NpcDeepLoadTlbLane.valid st (path_at i)) by (do 4 (destruct i;[exact V|]);lia).
   split;[exact (enabled _ _ _ H I W Mode)|exact (seen _ _ _ H U I W Mode)].
 - destruct (links _ I) as (_&A&D&B&_).
   split.
   + pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (StqWrite.flagbit _ _ H bare (proj1 StqStaBare.checked))) as E.
     rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ A) E)).
     unfold start in A0. rewrite A0,(StqStaResult.bare_eq _ _ H),(privilege _ _ H),Mode. reflexivity.
   + intro K. refine (PipelineDrobLoadFlow.seen _ _ _ H U I _ (or_intror D0)).
     destruct (NpcDeepLoadTlbLane.checked _ I) as (_&_&_&R&S&_).
     destruct (controls _ I) as (T&_).
     intros p b [G|[G|[G|[G|[]]]]];inversion G;subst.
     * exact (eq_trans (sense_of _ _ _ H T) K).
     * exact (eq_trans (sense_of _ _ _ H R) B0).
     * exact (eq_trans (sense_of _ _ _ H S) C0).
     * exact (eq_trans (sense_of _ _ _ H A) A0).
Qed.
Theorem packet init env s k i:DutTrace.legal init env s k -> (0<k)%nat -> (i<4)%nat ->
 StqStaMode.direct (fst(s k))=false -> flag (fst(s k)) (id(PipelineDrobPulse.fire(pulse(position i))))=true ->
 word (fst(s k)) (id(PtwDport.result (channel i)))<>0.
Proof.
 intros L K I M V. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
 set (st:=fst(s k)) in *. destruct (live_port _ _ _ H U I M V) as [E Y].
 destruct (links _ I) as (T&_&_&_&A&F&D).
 assert (R:exists t,PtwDCached.route s (channel i) k t).
 { unfold PtwDCached.route. cbv zeta. fold st. destruct (flag st (id(PtwDport.bypass (channel i)))) eqn:B.
   - exists (k-1)%nat. lia.
   - rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
      (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ F))) in B.
     pose proof (proj1 (orb_false_iff _ _) B) as [R C0].
     assert (Cache:cached st i=true) by (destruct (cached st i) eqn:CX;[reflexivity|specialize (Y eq_refl);congruence]).
     destruct (NpcDeepLoadTlbHitWay.exists_way _ _ _ H I Cache R) as (X&q&Q&C).
     destruct (list_at _ I) as (xs&W&Z0).
     assert (InQ:In q PtwDLayout.ways).
     { unfold PtwDLayout.ways. apply in_map_iff. exists (Z.to_nat q). split;[lia|apply in_seq;lia]. }
     assert (Eq:PtwDCache.selected st (NpcDeepLoadTlbOne.out i) xs=Some q).
     { apply (at_way _ _ _ _ _ H I Q C).
       - now rewrite Z0,<-in_rev.
       - intros p J. rewrite Z0,<-in_rev in J. unfold PtwDLayout.ways in J.
         apply in_map_iff in J as (a&<-&G). apply in_seq in G;lia. }
     destruct (NpcDeepStaTlbHistory.synchronized _ _ _ _ _ L K Q (NpcDeepLoadTlbResident.current _ _ _ _ H I Q C)) as (u&G&_).
     destruct u as [|t];[pose proof (proj1 G);lia|]. exists t,q. split;[|exact G]. split;[exact InQ|].
     exists (NpcDeepLoadTlbOne.out i),xs. exact (conj W Eq). }
 destruct R as [t R]. pose proof (PtwDCached.earlier _ _ _ _ R) as Age.
 unfold st. rewrite (PtwDCached.delivered _ _ _ _ _ _ L T E R).
 pose proof (proj1 (PtwAligned.aligned _ _ _ _ false (MatchPath.earlier _ _ _ _ _ L Age)
    (PtwDReady.from_port _ _ _ _ _ _ L T R))) as Valid.
 intro Zero. rewrite Zero in Valid;discriminate.
Qed.
End PipelineDrobLoadPkt.
