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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutPipelineWritePort.
Import PipelineWritePort.

From Huma Require Import HumaDutReadRoute HumaDutRobFlags HumaDutPipelineWriteCache
 HumaDutPipelineWriteDcl HumaDutPipelineWriteIndex HumaDutPipelineWriteL3.
Import HumaNative.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutPipelineWriteBus HumaDutStqWrite.
Import PipelineWriteBus.
Module NpcDeepLdIqS2Switch.
Import PipelineWriteCache NpcDeepLdIqS2Record.
Definition owned:=L 177352 15 254.
Definition pick_lsu:=L 177345 809 221.
Definition chosen:=L 177353 128 1.
Definition marked:=L 177354 130 78.
Definition tagged:=t (reply 17) 32 31.
Definition pending:=L 177351 122 919.
Lemma condition d st:observed d st -> flag st 177355=true -> word st 271575<>0.
Proof.
 intro H.
 assert (T:drives owned 1 (VExprUniOp VUniOr (op (old owner))) /\
    drives chosen 1 (la (op owned) (tap_expr 1 (slice1 bus 17))) /\ proper 1 (slice1 bus 17) /\
    drives marked 1 (la (op chosen) (tap_expr 1 tagged)) /\ proper 1 tagged /\
    drives switch 1 (la (op marked) (op pending)) /\ atwidth pending 1)
   by (vm_compute;repeat constructor;discriminate).
 destruct T as (A&B&C&D&E&G&X).
 pose proof (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ (width_of _ _ _ A))
   (RobFlags.bit_at _ _ H _ C)) as U.
 pose proof (logical _ _ H _ _ _ _ _ D U (RobFlags.bit_at _ _ H _ E)) as V.
 pose proof (logical _ _ H _ _ _ _ _ G V (tap_bit _ _ H _ _ _ X)) as K.
 change (flag st (id switch)=true -> word st (id (old owner))<>0).
 rewrite (ReadRoute.bit_value _ _ _ _ K),(reduce _ _ _ _ H (proj1 (proj1 NpcDeepLdIqS2Record.check)) A),!andb_true_iff,negb_true_iff,Z.eqb_neq.
 exact (fun Z=>proj1 (proj1 (proj1 Z))).
Qed.
Definition response st q i:=flag st (id (PipelineWriteL3.d (PipelineWriteL3.path i)))=true /\
 pick st 1 (PipelineWriteDcl.top i)=0 /\ PipelineWriteIndex.response st i=q.
Definition saved st q:=word st 271575<>0 /\ flag st 271577=true /\ bitSlice (word st 271576) 0 6=q.
Lemma fourth d st q: observed d st -> response st q 17 ->
 (flag st (id (live 17))=true /\ packet (word st (id (reply 17))) q) \/
 (flag st 177355=true /\ saved st q).
Proof.
 intros H [V [K R]].
 assert (T:atwidth switch 1 /\ atwidth (old previous) 1 /\ atwidth (live 17) 1 /\
  drives (L 177375 133 798) 1 (VExprCond (op switch) (node 271577) (op (live 17))) /\
  ArbBus.valid other /\ atwidth (reply 17) 32 /\
  drives (L 177376 133 799) 32 (VExprCond (op switch) (ArbBus.expr other) (op (reply 17))))
 by (vm_compute;repeat constructor;discriminate).
 destruct T as (A&B&C&D&E&F&G).
 pose proof (tap_bit _ _ H _ _ _ A) as U.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D U
    (PhysicalPc.get _ _ H _ _ _ _ B) (PhysicalPc.get _ _ H _ _ _ _ C)) as X.
 pose proof (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) G U
    (ArbBus.evaluate _ _ _ H E) (PhysicalPc.get _ _ H _ _ _ _ F)) as Y.
 change (word st (id (L 177375 133 798))=?1=true) in V.
 assert (W:packet (word st (id (L 177376 133 799))) q) by exact (conj K R).
 rewrite X in V. rewrite Y in W. destruct (flag st (id switch)) eqn:Z.
 - right. split;[exact Z|]. split;[exact (condition d st H Z)|]. split;[exact V|].
   pose proof (proj2 W) as T.
   change (StqWrite.cut (parts 0 (word st 271576) 1 31) 0 6=q) in T.
   rewrite StqWrite.cut_split in T by lia. exact T.
 - left. exact (conj V W).
Qed.
End NpcDeepLdIqS2Switch.
