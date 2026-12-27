From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBHeldFirst.

From Huma Require Import HumaDutStqDataForward.

From Huma Require Import HumaDutMatchDecodeBus HumaDutStqFastTypeQBHeldFirst.

From Huma Require Import HumaDutStqFastTypeQBWakeMulReg HumaDutStqFastTypeQBWakeMulEnter HumaDutStqFastTypeQBWakeMulSend.
From Huma Require Import HumaDutStqFastTypeQBWakeWitness.
From Huma Require Import HumaDutPipelineWakeMulMask HumaDutPipelineWakeMulProtected HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBWakeStart HumaDutCsrPathIqPairSource HumaDutRobDoneOrigin HumaDutStateNextLocal
 HumaDutStqFastTypeQBHeldMaskPort HumaDutStqFastTypeQBHeldDest HumaDutCsrPathRowLaunch.
Module StqFastTypeQBWakeMul.
Definition eligible init env (s:nat->IFF) p v :=
 (flag (fst(s p)) 53563=false /\ flag (fst(s(S p))) 53563=false) \/
 (DutTrace.legal init env s (S(S p)) /\ StqFastTypeQPlain.no_atomic s (S(S p)) /\
 DutTrace.signal (env (S p)) reset_n_id 1 1 /\ flag (fst(s(S p))) 89879=false /\
 exists n, StqFastTypeQBWakeStart.owner s (S p) v n /\ StateNextLocal.in_window (fst(s(S(S p)))) n).

Import StqFastTypeQBWakeMulReg StqFastTypeQBWakeMulEnter StqFastTypeQBWakeMulSend.
Theorem hit_port init env s p b :
 DutTrace.legal init env s (S p) -> (0<p)%nat -> DutTrace.signal (env p) reset_n_id 1 1 ->
 flag (fst(s p)) (id (live b))=true -> eligible init env s p (top (fst(s p)) (key_ b)) ->
 StqFastTypeQBWakeWitness.hit_port (fst(s(S p))) (top (fst(s p)) (key_ b)).
Proof.
 destruct p as [|p];[lia|]. intros L P R A OK.
 pose proof (DutEdge.previous _ _ _ _ L) as Lp. pose proof (DutEdge.previous _ _ _ _ Lp) as L0.
 destruct (DutEdge.at_edge _ _ _ _ Lp) as [a [J U]].
 destruct (MatchDecodeBus.reset _ _ _ _ L0) as [d [H X]].
 destruct (registered _ _ _ _ _ _ H J U X A) as [Z [K Q]].
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ L0) as [[_ Y]|[Age W]].
 { unfold MatchDecodeBus.powered,flag,word in Z. change (sfind 2 (env p)=value 1 0) in Y. rewrite Y in Z. discriminate. }
 pose proof (PrfEdge.running _ _ _ _ Lp W) as T.
 destruct (Frame.at_edge _ _ _ _ Lp) as [f D].
 assert (Guard:forall c, let u:=PipelineWakeMulMask.lane c in
   flag (fst(s p)) (CsrPathRowLaunch.emit u)=true ->
   flag (fst(s p)) (StqFastTypeQBHeldMaskPort.fire u)=true ->
   StqFastTypeQBHeldDest.dest (fst(s p)) u=top (fst(s(S p))) (key_ b) ->
   enabled (fst(s(S p))) u /\ open_slot (fst(s(S p))) (fst(s(S(S p)))) c).
 { intros c u Em Fire Eq. destruct OK as [[M N]|[L3 [N3 [Power [Clear [n [Owner Win]]]]]]].
   - split;left;assumption.
   - pose proof (PipelineWakeMulProtected.sound init env s p u _ n L3 N3 Age ltac:(destruct c;cbn [u PipelineWakeMulMask.lane];lia)
       Em Eq W Power Owner Win) as Safe.
     destruct (PipelineWakeMulMask.valid init env s p c L W Fire Safe) as [A1 A2].
     pose proof (CsrPathIqPairSource.active env _ _ _ (proj1 (proj1 Owner))) as Live.
     destruct (RobOrigin.back _ _ _ _ _ L (proj1 Live)) as [_ [No _]].
     split;right;split;assumption. }
 rewrite Q. unfold top. destruct K as [[Y B]|[Y B]];rewrite B.
 - destruct (issue0 _ _ _ T D Y) as [Em [Fire Enter]].
   destruct (Guard false Em Fire) as [M N].
   { rewrite Q. unfold top. rewrite B.
     change (StqWrite.cut (word (fst(s p)) 16304) 158 7=StqWrite.cut (parts
       (StqWrite.cut (word (fst(s p)) 16304) 158 7) (StqWrite.cut (word (fst(s p)) 16304) 38 32) 7 32) 32 7).
     symmetry. apply full. exact (bitSlice_bounds 158 165 (word (fst(s p)) 16304)). }
   destruct (Enter M) as [En [Tag Bit]].
   pose proof (send0_when _ _ _ _ L P R N En Bit) as G. rewrite Tag in G.
   change (StqFastTypeQBWakeWitness.hit_port (fst(s(S(S p)))) (StqWrite.cut (parts
     (StqWrite.cut (word (fst(s p)) 16304) 158 7) (StqWrite.cut (word (fst(s p)) 16304) 38 32) 7 32) 32 7)).
   rewrite full; [exact G|exact (bitSlice_bounds 158 165 (word (fst(s p)) 16304))].
 - destruct (issue2 _ _ _ T D Y) as [Em [Fire Enter]].
   destruct (Guard true Em Fire) as [M N].
   { rewrite Q. unfold top. rewrite B.
     change (StqWrite.cut (word (fst(s p)) 16623) 158 7=StqWrite.cut (parts
       (StqWrite.cut (word (fst(s p)) 16623) 158 7) (StqWrite.cut (word (fst(s p)) 16623) 38 32) 7 32) 32 7).
     symmetry. apply full. exact (bitSlice_bounds 158 165 (word (fst(s p)) 16623)). }
   destruct (Enter M) as [En [Tag Bit]].
   pose proof (send2_when _ _ _ _ L P R N En Bit) as G. rewrite Tag in G.
   change (StqFastTypeQBWakeWitness.hit_port (fst(s(S(S p)))) (StqWrite.cut (parts
     (StqWrite.cut (word (fst(s p)) 16623) 158 7) (StqWrite.cut (word (fst(s p)) 16623) 38 32) 7 32) 32 7)).
   rewrite full; [exact G|exact (bitSlice_bounds 158 165 (word (fst(s p)) 16623))].
Qed.
Theorem fast_port init env s p b :
 DutTrace.legal init env s (S p) -> (0<p)%nat -> DutTrace.signal (env p) reset_n_id 1 1 ->
 flag (fst(s p)) (id (live b))=true -> flag (fst(s p)) 53563=false -> flag (fst(s(S p))) 53563=false ->
 StqFastTypeQBWakeWitness.hit_port (fst(s(S p))) (top (fst(s p)) (key_ b)).
Proof.
 intros L P R A M N. exact (hit_port _ _ _ _ _ L P R A (or_introl (conj M N))).
Qed.
Theorem fast init env s p b :
 DutTrace.legal init env s (S p) -> (0<p)%nat -> DutTrace.signal (env p) reset_n_id 1 1 ->
 flag (fst(s p)) (id (live b))=true -> flag (fst(s p)) 53563=false -> flag (fst(s(S p))) 53563=false ->
 StqDataForward.fast (fst(s(S p))) (top (fst(s p)) (key_ b))=true.
Proof.
 intros H0 H1 H2 H3 H4 H5. apply StqFastTypeQBWakeWitness.fast.
 exact (fast_port _ _ _ _ _ H0 H1 H2 H3 H4 H5).
Qed.
End StqFastTypeQBWakeMul.
