From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutFrame HumaDutPriority HumaDutRobDoneSpan HumaDutStqDataVersion
 HumaDutCsrPathIqDependency HumaDutCsrPathIqVersionWriter HumaDutCsrPathIqVersion
 HumaDutFrontRetired HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBDVersion.
Module PipelineVersion.
Section Sample.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j i:nat) (r:Z) (p m:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis E:Priority.event (env j) (env(S j)) (fst(s j)) i.
Hypothesis I:(i<8)%nat.
Hypothesis N:StqFastTypeQPlain.no_atomic s j.
Hypothesis B:0<r<32.
Hypothesis W:CsrPathIqVersionWriter.writer env s j i p m.
Theorem linked : CsrPathIqVersion.linked env s j i r p m.
Proof.
 refine (CsrPathIqDependency.automatic init env s j i r p m L N
   (FrontRetired.pending _ _ _ _ L N) _ W ltac:(lia) B).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct W as (t&b&A&_). split;[pose proof (proj1 (proj1 A));lia|].
 exact (proj1 (proj2 (RobSpan.spec _ _ H) i) (proj2 (proj2 E))).
Qed.
Theorem read : StqFastTypeQBDVersion.read_at (fst(s p)) m r =
 snd (StqDataVersion.version (fst(s j)) j i r).
Proof.
 refine (CsrPathIqVersion.sound _ _ _ _ i _ p m L (proj1 (proj2 E)) ltac:(lia) B _ linked).
 destruct W as (t&b&A&D). pose proof (proj1 (proj1 A)). pose proof (proj1 D). lia.
Qed.
End Sample.
End PipelineVersion.
