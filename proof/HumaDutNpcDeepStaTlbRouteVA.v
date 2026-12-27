From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.

Import Stq StqWrite.

From Huma Require Import HumaDutStqStaResult.

From Huma Require Import HumaDutStqStaRequest HumaDutStqStaTrRows.

From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
From Huma Require Import HumaDutStqFastTypeQBPort HumaDutStqStaHistory HumaDutStqStaStage
 HumaDutStqStaFields HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutNpcDeepStaTlbOrigin HumaDutStqFastTypeQBDirect
 HumaDutStqStaMux HumaStore HumaDutNpcDeepStaTlbLane.
Module NpcDeepStaTlbRouteVA.
Import StqFastTypeQBChoice StqFastTypeQBTarget StqFastTypeQBPort NpcDeepStaTlbOrigin.
Lemma hit init env s j i q:DutTrace.legal init env s j -> 0<=i<3 ->
 selected (fst(s j)) i=true -> word (fst(s j)) (id(tag i))=q ->
 StqStaStage.member_port (port i) /\ StqStaReplay.hit env s j q (port i)=true.
Proof.
 intros L I S T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBDirect.active _ _ H _ I S) as (p&Q&A).
 assert (E:q=p).
 { pose proof A as Y. unfold StqStaMux.hit,HumaStore.sd_hit in Y. rewrite !andb_true_iff in Y.
   pose proof (proj1 (Z.eqb_eq _ _) (proj2 (proj1 (proj1 Y)))) as V.
   rewrite <- T. assert (i=0 \/ i=1 \/ i=2) as D by lia.
   destruct D as [-> | [-> | -> ]];exact V. }
 subst p. assert (P:StqStaStage.member_port (port i) /\ StqStaStage.source (port i)=StqFastTypeQBDirect.lane i).
 { assert (i=0 \/ i=1 \/ i=2) as D by lia.
   destruct D as [-> | [-> | -> ]];split;try reflexivity;unfold StqStaStage.member_port;cbn;auto. }
 split;[exact (proj1 P)|]. rewrite <- (proj1 (StqStaReplay.values _ _ _ _ _ _ L (proj1 P))),(proj2 P).
 exact A.
Qed.
Theorem route init env s j n q : DutTrace.legal init env s j -> 0<=q<64 -> (n<3)%nat ->
 let a:=NpcDeepStaTlbLane.path_at n in StqStaResult.grant (fst(s j)) q=Some a ->
 let v:=StqStaRequest.request_at env s j a in
 (StqFastTypeQBPayloadValid.available (fst(s j)) q 21=true /\ v=StqStaHistory.addr env s j q) \/
 exists p,StqStaStage.member_port p /\ StqStaReplay.hit env s j q p=true /\ v=StqStaReplay.va env s j p.
Proof.
 intros L Q N a R v. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (A:forall b,(b=t0 \/ b=t1 \/ b=t2) -> StqWrite.flag_of (fst (s j)) (StqFastTypeQBTarget.hit (final b) (StqStaTrRows.gates q))=true ->
   NpcDeepStaTlbOrigin.source env s j q (StqStaRequest.request_at env s j (path b))).
 { intros b B E. assert (P:final b=p0 \/ final b=p1 \/ final b=p2)
     by (destruct B as [-> | [-> | -> ]];[left|right;left|right;right];reflexivity).
   destruct (decode _ _ _ _ H Q P E) as [M Z]. rewrite <- Z. exact (NpcDeepStaTlbOrigin.chosen _ _ _ _ L b B M). }
 assert (S:NpcDeepStaTlbOrigin.source env s j q v).
 { unfold StqStaResult.grant in R. unfold v,a in *.
   destruct (flag_of _ (StqStaTrRows.h2 _)) eqn:T2.
   - destruct n as [|[|[|n]]];try discriminate R;[|lia]. exact (A t2 (or_intror (or_intror eq_refl)) T2).
   - destruct (flag_of _ (StqStaTrRows.h1 _)) eqn:T1.
     + destruct n as [|[|[|n]]];try discriminate R. exact (A t1 (or_intror (or_introl eq_refl)) T1).
     + destruct (flag_of _ (StqStaTrRows.h0 _)) eqn:T0;[|discriminate].
       destruct n as [|[|[|n]]];try discriminate R. exact (A t0 (or_introl eq_refl) T0). }
 destruct S as [S|(i&I&B&T&V)];[left;exact S|].
 right. destruct (hit _ _ _ _ _ _ L I B T) as [P W]. exists (port i). exact (conj P (conj W V)).
Qed.
End NpcDeepStaTlbRouteVA.
