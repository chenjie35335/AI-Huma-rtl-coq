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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneAllocation
 HumaDutRobDoneRetention HumaDutWbRobEdge HumaDutExLoadLatest HumaDutExLoadMaskCore
 HumaDutExLoadOrigin HumaDutExLoadAudit HumaDutExLoadLast HumaDutExLoadSteps HumaDutReadRoute.
From Huma Require Import HumaDutExLoadOrder HumaDutPipelineLoadAgStay HumaDutExLoadTimeline HumaDutRobDoneEnqueue.
Module PipelineLoadPfClear.
Import PipelineLoadAgStay ExLoadOrigin ExLoadAudit ExLoadSteps.
Definition wired r i := drives (trigger(fst r)) 1 (la (op (sender i)) (op en)) /\
 Bus.key (ExLoadMask.address (selector (snd r)))=nth i RobDispatch.destination 0 /\
 offset (ExLoadMask.address (selector (snd r)))=Some 0.
Lemma wires:Forall2 wired (firstn 8 rows) (rev (seq 0 8)).
Proof. do 8 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Local Opaque ExLoadOrder.stages operations rows.
Lemma row x p:In (x,p) (firstn 8 rows) -> exists i,(i<8)%nat /\ wired (x,p) i.
Proof.
 intro I. assert (Y:exists i,In i (rev (seq 0 8)) /\ wired (x,p) i).
 { pose proof wires as W. revert I. induction W as [|u i xs ys H W IH];[contradiction|].
   intros [->|B];[exists i;split;[now left|exact H]|]. destruct (IH B) as [q [C D]]. exists q. split;[now right|exact D]. }
 destruct Y as [i [M D]]. apply (proj2 (in_rev _ _)) in M. apply in_seq in M. exists i. split;[lia|exact D].
Qed.
Theorem issued d st n : observed d st -> (n<128)%nat -> WbRobEdge.replaced st n=false ->
 ExLoadTimeline.reset st=false ->
 ExLoadLast.winner st (Z.of_nat n)<>None -> exists b,ExLoadLast.issued st (Z.of_nat n) b.
Proof.
 intros H N No F W. destruct (ExLoadLast.winner st (Z.of_nat n)) as [p|] eqn:E;[|contradiction].
 destruct (ExLoadOrigin.included _ _ _ _ _ E) as (x&M&T&G).
 change (In (x,p) rows) in M. rewrite <- (firstn_skipn 8 rows) in M. apply in_app_iff in M as [M|M].
 - exfalso. destruct (row _ _ M) as (i&I&D&Y&Z). cbn [fst snd] in D,Y,Z.
   destruct (PipelineLoadAgStay.pins _ I) as (S0&A&B&_).
   rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ B))),S0 in T.
   rewrite (RobRetention.replaced _ _ N) in No.
   assert (R:RobAllocation.fire st n=true).
   { apply (proj2 (RobAllocation.exact_lane _ _ H _ N)). exists i. split;[exact (conj I T)|].
     unfold ExLoadMask.target,pick in G. rewrite Y,Z in G. unfold RobDispatch.index.
     exact (eq_trans (eq_sym (StqWrite.cut_zero _ 7 ltac:(lia))) G). }
   congruence.
 - assert (Q:exists z,ExLoadOrigin.wired (x,p) z).
   { pose proof ExLoadOrigin.table as C. revert M. induction C as [|u v xs ys A C IH];[contradiction|].
     intros [->|B];[exists v;exact A|exact (IH B)]. }
   destruct Q as (z&_&_&Q&_). cbn [snd] in Q. destruct (act p) as [r|b] eqn:X;[contradiction|].
   exists b. split;[exact F|exists p;auto].
Qed.
End PipelineLoadPfClear.
