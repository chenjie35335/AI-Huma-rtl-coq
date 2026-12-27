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
 HumaDutPipelineDataCompare HumaDutPipelineDataHistory HumaDutPipelineDataForm HumaDutPipelineDportNonzero
 HumaDutNpcDeepStaTlbChannel HumaDutPtwNextResult HumaDutPtwNextTags HumaDutPtwNextPayload HumaWalkChecker HumaDutPtwNextObserved HumaDutStqWrite HumaDutNpcDeepStaTlbSource.
Module PipelineDataCached.
Import PipelineDataMatch.
Definition chan i:=nth i PtwDport.channels (NpcDeepLoadTlbChannel.channel O).
Lemma masks d st i:observed d st -> (i<7)%nat ->
 exists m xs, In (chan i,m,xs) PtwDCacheRows.table /\ map PtwDCache.n xs=rev PtwDLayout.ways /\
 (forall q,0<=q<64 -> (pick st 1 (ReadZero.t m 64 q)=?1)=true ->
 NpcDeepStaTlbBitmap.present st q=true /\ flag st (id (PipelineDataCompare.request i q))=true).
Proof.
 intros H N. unfold PipelineDataCompare.request. destruct (Nat.ltb i 4) eqn:T.
 - apply Nat.ltb_lt in T. assert (E:chan i=NpcDeepLoadTlbChannel.channel i) by (do 4 (destruct i;[reflexivity|]);lia).
   destruct (NpcDeepLoadTlbCache.list_at _ T) as (xs&B&R).
   rewrite E. exists (NpcDeepLoadTlbOne.out i),xs. split;[exact B|]. split;[exact R|].
   intros q Q X. exact (conj (NpcDeepLoadTlbResident.current _ _ _ _ H T Q X) (PipelineDataRequest.Load.current _ _ _ _ H T Q X)).
 - apply Nat.ltb_ge in T. assert (B:(i-4<3)%nat) by lia.
   assert (E:chan i=NpcDeepStaTlbChannel.channel (i-4)) by (do 7 (destruct i;[first [lia|reflexivity]|]);lia).
   destruct (NpcDeepStaTlbCache.list_at _ B) as (xs&Y&R).
   rewrite E. exists (NpcDeepStaTlbOne.out (i-4)),xs. split;[exact Y|]. split;[exact R|].
   intros q Q X. exact (conj (NpcDeepStaTlbResident.current _ _ _ _ H B Q X) (PipelineDataRequest.Sta.current _ _ _ _ H B Q X)).
Qed.
Lemma high x:0<=x<2^20 -> StqWrite.cut x 10 10=x/1024.
Proof.
 intro B. unfold StqWrite.cut. rewrite bitSlice_alt by lia. change (x/1024 mod 1024=x/1024).
 apply Z.mod_small. change (0<=x<1048576) in B. split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia.
Qed.
Lemma packet init env s k i (L:DutTrace.legal init env s k) (K:(0<k)%nat) (I:(i<7)%nat):
 let st:=fst(s k) in let c:=chan i in let z:=word st (id (PtwDport.result c)) in
 flag st (id(PtwDport.bypass c))=false -> z<>0 ->
 exists r a, PtwAligned.consistent z r a /\ a/1024=va st i/1024 /\ (HumaWalkChecker.dut_descend (PtwObserved.pte z)=true -> a mod 1024=va st i mod 1024).
Proof.
 intros st c z B NZ. unfold z in NZ |- *. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. fold st in H,U.
 assert (C:In c PtwDport.channels) by (apply nth_In;exact I).
 assert (E:flag st (id(PtwDport.enabled c))=true).
 { destruct (flag st (id(PtwDport.enabled c))) eqn:A;[reflexivity|].
   destruct (proj1 (Forall_forall _ _) PtwDport.wiring c C) as (P&_&_&_&_&M&O).
   pose proof (tap_bit _ _ H _ _ _ P) as X. rewrite A in X.
   exfalso. apply NZ. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ 0 O
     ltac:(lia) X (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M)) ltac:(split;[lia|reflexivity]))). }
 destruct (masks _ _ _ H I) as (m&xs&Y&W&F). fold c in Y.
 rewrite (PtwDport.drive _ _ _ H U C E) in NZ. unfold PtwDport.payload in NZ. rewrite B in NZ.
 rewrite (PtwDCache.lookup _ _ H U _ _ _ C (PtwDCacheRows.verified _ _ _ Y) E B) in NZ.
 destruct (PtwDCache.selected _ _ _) as [q|] eqn:X;[|contradiction].
 destruct (PipelineDportNonzero.winner _ _ _ _ X) as [J A]. rewrite W,<-in_rev in J.
 assert (Q:0<=q<64) by (unfold PtwDLayout.ways in J;apply in_map_iff in J as (r&<-&D);apply in_seq in D;lia).
 destruct (F _ Q A) as [V Match].
 destruct (NpcDeepStaTlbHistory.synchronized _ _ _ _ _ L K Q V) as (u&G&_).
 destruct u as [|t];[pose proof (proj1 G);lia|].
 assert (R:PtwDCached.route s c k t).
 { unfold PtwDCached.route. cbv zeta. fold st. rewrite B. exists q. split;[|exact G]. split;[exact J|]. now exists m,xs. }
 pose proof (PtwDReady.from_port _ _ _ _ _ _ L C R) as Ready.
 pose proof (MatchPath.earlier _ _ _ _ _ L (PtwDCached.earlier _ _ _ _ R)) as T.
 pose proof (PtwAligned.aligned _ _ _ _ false T Ready) as Aligned.
 unfold st. rewrite (PtwDCached.delivered _ _ _ _ _ _ L C E R).
 exists (PtwTags.stored_r (fst(s(S t))) false),(word (fst(s(S t))) 271558). split;[exact Aligned|].
 destruct (PipelineDataVerified.valid _ _ H _ _ I Q Match) as [Hi Lo].
 destruct (PipelineDataHistory.tags _ _ _ _ _ _ L Q V G) as [N D]. fold st in N,D.
 rewrite N in Hi,Lo. rewrite D in Lo.
 split.
 - destruct (Frame.at_edge _ _ _ _ T) as [g O].
   assert (P:proper 20 (NpcDeepStaTlbSource.vpn (NpcDeepStaTlbSource.port i))).
   { clear - I. do 7 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. }
   rewrite (high _ (proj1 (PhysicalPc.get g _ O 271558 20 874 306 ltac:(vm_compute;auto)))),
      (high (va st i) (proj1 (good_tap _ _ H 20 _ ltac:(lia) P))) in Hi. exact Hi.
 - intro Child.
   assert (Z0:word (fst(s(S t))) 271553=0).
   { destruct (PtwResult.response_spec _ _ _ _ false T Ready) as [(_&_&_&_&R0)|(_&_&_&_&R0)];[exact R0|].
     unfold PtwResult.upper in R0. rewrite (proj1 (proj2 (proj2 Aligned))),Child in R0. exact R0. }
   specialize (Lo Z0). rewrite !StqWrite.cut_zero in Lo by lia. exact Lo.
Qed.
End PipelineDataCached.
