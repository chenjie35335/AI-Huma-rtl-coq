From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutPipelineL1Unique HumaDutPipelineLoadPaMode HumaDutNpcDeepLdIqLsuTlMux.

From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaAccept
 HumaDutPipelineLoadPaVa HumaDutPipelineLoadPaRead HumaDutPipelineLoadPaForward HumaDutInput
 HumaDutWbRobRetained HumaDutPipelineAgUnique HumaDutNpcDeepLdIqRpUnique HumaDutStqFastTypeQPlain
 HumaDutExLoadAgHistory HumaDutLdOwnerHistory.
From Huma Require Import HumaNative.
Module PipelineLoadPaMatch.
Import PipelineL1Unique PipelineLoadPaForward.
Theorem aligned init env s k q n a p i:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> 0<=q<64 ->
 ExLoadAgHistory.paired s k q n a -> (a<=p<k)%nat -> (14<=i<18)%nat ->
 NpcDeepLdIqLsuTlMux.target (fst(s p)) q i=true ->
 PipelineLoadPaMode.virt (fst(s p)) i=PipelineLoadPaAccept.va (fst(s a)) q.
Proof.
 intros L N B [Alloc [NA [AK [AC No]]]] T I X.
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as Lp.
 pose proof (DutEdge.previous _ _ _ _ Lp) as P.
 assert (NP:StqFastTypeQPlain.no_atomic s (S p)) by (intros b u U;apply N;lia).
 destruct (DutInput.at_edge _ _ _ _ P) as [d [H [R K]]].
 destruct (PipelineLoadPaSource.source _ _ _ _ H I X) as (u&U&Y&O&M&V). rewrite V.
 destruct (lt_dec u 4) as [G|G].
 - destruct (agu _ _ G Y) as [A D].
   assert (E:a=p).
   { destruct (Nat.eq_dec a p);[assumption|].
     pose proof (to_hit _ _ H q _ G A (eq_sym (eq_trans M D))) as Z.
     rewrite (No p ltac:(lia)) in Z. discriminate. }
   subst p. destruct (source_of _ _ H _ B AC) as (l&J&Z&S&Acc).
   assert (u=l).
   { destruct (Nat.eq_dec u l) as [Eq|Ne];[assumption|]. exfalso.
     apply (PipelineAgUnique.separated _ _ _ _ Lp NP ltac:(lia) u l G J Ne A Z).
     exact (eq_trans (eq_sym (eq_trans M D)) (eq_sym S)). }
   now subst l.
 - destruct (rp _ u ltac:(lia) Y) as [A D].
   assert (Gt:(a<p)%nat).
   { destruct (Nat.eq_dec a p);[|lia]. subst p.
     destruct (source_of _ _ H _ B AC) as (l&J&Z&S&Acc). exfalso.
     apply (NpcDeepLdIqRpUnique.cross _ _ _ _ Lp NP ltac:(lia) l (u-4)%nat J ltac:(lia) Z A).
     exact (eq_trans S (eq_trans M D)). }
   assert (Routed:routed d (fst(s p))).
   { intros f b m W. unfold input_at in W.
     destruct (row_at inputs b m) as [[z w v c e]|] eqn:E; [|contradiction].
     destruct c; [contradiction|]. change (z=f) in W. subst f.
     destruct (K _ _ _ E) as [x [_ F]]. eexists. exact (eq_trans (R _ _ _ E) F). }
   rewrite (PipelineLoadPaRead.address _ _ q u H Routed B ltac:(lia) M).
   apply (PipelineLoadPaVa.retained _ _ _ _ q n a P B).
   apply LdOwnerHistory.most_recent in Alloc as [_ [F J]].
   split;[apply LdOwnerHistory.most_recent;repeat split;try lia;try assumption;intros;apply J;lia|].
   split;[exact NA|]. split;[exact Gt|]. split;[exact AC|]. intros;apply No;lia.
Qed.
End PipelineLoadPaMatch.
