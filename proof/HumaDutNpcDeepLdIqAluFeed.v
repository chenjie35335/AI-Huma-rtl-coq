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
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExAluEnable HumaDutExMulDispatch.

From Huma Require Import HumaDutCsrPathRowIssue HumaDutStqFastTypeQBHeldDest.

From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutStqFastTypeQBHeldLaunch.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutStqFastGate HumaDutStqDataMerge
 HumaDutStqFastTypeQBHeldPacketRoute.
Module NpcDeepLdIqAluFeed.
Import StqFastTypeQBHeldSelectAlu StqFastTypeQBHeldPacketRoute StqFastGate.
Definition line u:=nth u [25;22;20;18;17;16]%nat O.
Lemma pins d st u v :
 observed d st -> (u<6)%nat -> StqDataMerge.hit st v (feed (line u))=true ->
 exists p path f t r block, StqFastTypeQBHeldLaunch.circuit u p path f t r block /\
 id (ExAluEnable.fire p)=fire u /\ id (ExAluEnable.held p)=held u /\
 flag st (id (ExAluEnable.en p))=true /\ word st (id (ExMulDispatch.dest path))=v.
Proof.
 intros H U A. pose proof (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ A))) as B.
 destruct u as [|[|[|[|[|[|u]]]]]];try lia.
 - eexists _,_,_,_,_,_. split;[exact wired0|]. split;[reflexivity|]. split;[reflexivity|].
   exact (conj (grant25 _ _ _ H A) B).
 - eexists _,_,_,_,_,_. split;[exact wired1|]. split;[reflexivity|]. split;[reflexivity|].
   exact (conj (grant22 _ _ _ H A) B).
 - eexists _,_,_,_,_,_. split;[exact wired2|]. split;[reflexivity|]. split;[reflexivity|].
   exact (conj (grant20 _ _ _ H A) B).
 - eexists _,_,_,_,_,_. split;[exact wired3|]. split;[reflexivity|]. split;[reflexivity|].
   exact (conj (grant18 _ _ _ H A) B).
 - eexists _,_,_,_,_,_. split;[exact wired4|]. split;[reflexivity|]. split;[reflexivity|].
   exact (conj (grant17 _ _ _ H A) B).
 - eexists _,_,_,_,_,_. split;[exact wired5|]. split;[reflexivity|]. split;[reflexivity|].
   exact (conj (grant16 _ _ _ H A) B).
Qed.
Theorem prior init env s j u v :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat ->
 StqDataMerge.hit (fst(s j)) v (feed (line u))=true ->
 exists k n,(n<128)%nat /\ StqFastTypeQBHeldRelay.prior s j n u k /\
 StqFastTypeQBHeldDest.dest (fst(s k)) u=v.
Proof.
 intros L J U A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (pins _ _ u v H U A) as (p&path&f&t&r&block&C&X&Y&E&D).
 destruct (StqFastTypeQBHeldLaunch.launch _ _ _ _ _ _ _ _ _ _ _ L J C
   (StqFastTypeQBHeldRelay.high _ _ _ H (proj1 C) E)) as (k&K&F&_&Z&R&G&T).
 set (n:=Z.to_nat (CsrPathRowIssue.tag (fst(s k)) u)).
 assert (B:0<=CsrPathRowIssue.tag (fst(s k)) u<128) by exact (bitSlice_bounds 19 26 _).
 assert (W:CsrPathRowIssue.tag (fst(s k)) u=Z.of_nat n) by (unfold n;lia).
 rewrite X in G,T. rewrite Y in T.
 exists k,n. split;[lia|]. split;[exact (conj K (conj F (conj W (conj G (conj T R)))))|congruence].
Qed.
End NpcDeepLdIqAluFeed.
