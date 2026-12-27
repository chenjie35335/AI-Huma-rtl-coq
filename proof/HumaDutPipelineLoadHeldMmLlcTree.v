From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcEntryPins HumaDutPipelineLoadHeldMmLlcRoute HumaDutPipelineLoadHeldMmLlcBits.
Module PipelineLoadHeldMmLlcTree.
Import PipelineLoadHeldMmLlcEntryPins PipelineLoadHeldMmLlcRoute PipelineLoadHeldMmLlcBits.
Lemma route d st i (H:observed d st) (I:(i<8)%nat) :
 (word st (id (master i))=0 /\ word st (id (tid i))=0) \/
 exists j, (j<=i)%nat /\ selected st j=true /\ word st (id (master i))=word st (line j 268696) /\
 word st (id (tid i))=word st (line j 268693).
Proof.
 induction i as [|i IH].
 - destruct (masked_pair d st O H I) as [A B].
   change (master O) with (mastermask O). change (tid O) with (tidmask O).
   rewrite A,B. destruct (selected st O) eqn:E.
   + right. exists O. repeat split;auto.
   + left;auto.
 - destruct (masked_pair d st (S i) H I) as [A B].
   destruct (chains_ok i ltac:(lia)) as (M&T&X&Y&Z&W).
   rewrite (combine d st H 2 _ _ _ ltac:(lia) M X Y), (combine d st H 4 _ _ _ ltac:(lia) T Z W),A,B.
   specialize (IH ltac:(lia)).
   destruct (selected st (S i)) eqn:E.
   + destruct IH as [[U V]|(j&J&F&_)].
     * rewrite U,V,!Z.lor_0_l. right. exists (S i);repeat split;auto.
     * unfold selected in E,F. apply andb_true_iff in E as [E _]; apply andb_true_iff in F as [F _].
       apply andb_true_iff in E as [_ E]; apply andb_true_iff in F as [_ F].
       apply Z.eqb_eq in E;apply Z.eqb_eq in F;lia.
   + rewrite !Z.lor_0_r. destruct IH as [U|(j&J&F)].
     * left;exact U.
     * right. exists j;split;[lia|exact F].
Qed.
Lemma choose d st (H:observed d st) (V:flag st 195888=true) :
 exists i,(i<8)%nat /\ flag st (line i 268702)=true /\ word st (line i 268696)=3 /\ word st 197696=word st (line i 268693).
Proof.
 apply (PtwDirect.hit d st H 195888 218 53 197691 195887 197 209 198 309 ltac:(vm_compute;reflexivity)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in V as [_ V].
 pose proof (NpcDeepIqBranch.equal d st H (L 195887 198 309) 2 (node 197693) (RV.lit 2 3) _ 3
   ltac:(vm_compute;reflexivity) (PhysicalPc.get _ _ H 197693 2 197 210 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as B.
 change (flag st (id (L 195887 198 309))=true) in V.
 rewrite (ReadRoute.bit_value _ _ _ _ B),Z.eqb_eq in V.
 destruct (route d st 7 H ltac:(lia)) as [[U _]|(j&J&F&G&T)].
 - change (word st 197693=0) in U. rewrite U in V. discriminate V.
 - exists j;split;[lia|]. apply andb_true_iff in F as [_ F]. split;[exact F|].
   split;[rewrite <-G;exact V|exact T].
Qed.
End PipelineLoadHeldMmLlcTree.
