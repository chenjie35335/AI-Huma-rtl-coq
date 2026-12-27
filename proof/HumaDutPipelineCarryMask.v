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

From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2
 HumaDutExAluDispatch3.
From Huma Require Import HumaDutGprIqLayout.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskEdge HumaDutStqFastTypeQBHeldLaunch
 HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutStqFastTypeQBHeldMaskGate HumaDutStqFastTypeQBHeldMaskEdge
 HumaDutStqFastTypeQBHeldBefore HumaDutNpcDeepLdIqAluFeed HumaDutNpcDeepLifeWait
 HumaDutStqFastTypeQBHeldBlock0 HumaDutStqFastTypeQBHeldBlock1 HumaDutStqFastTypeQBHeldBlock2
 HumaDutStqFastTypeQBHeldBlock3 HumaDutStqFastTypeQBFwdRoute HumaDutStqFastGate HumaDutStqWrite
 HumaDutGprIqLayout HumaDutPrfEdge HumaDutTrace HumaDutEdge HumaDutStqFastTypeQBClear
 HumaDutStqDataMerge HumaDutGuard HumaDutBus.
Import LoadLogic Bus ReadZero StqFastTypeQBHeldMaskGate StqFastTypeQBHeldSelectAlu
 NpcDeepLdIqAluFeed StqFastGate StqFastTypeQBFwdRoute.

Module PipelineCarryMask.
Definition port u:=nth u [ExAluDispatch0.port;ExAluDispatch1.port;ExAluDispatch2.port;ExAluDispatch3.port] ExAluDispatch0.port.
Lemma pins u:(u<4)%nat -> exists a f t x m b,wired u (port u) a f t x m b.
Proof.
 intro U. destruct u as [|[|[|[|u]]]];[| | | |lia].
 - exists ExAluDispatch0.path,ExAluDispatch0.fresh,ExAluDispatch0.old,(L 236559 849 587),(L 52747 59 113),(L 52757 355 258).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch0.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch0.captured|]. split;[exact ExAluDispatch0.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch1.path,ExAluDispatch1.fresh,ExAluDispatch1.old,(L 236733 849 761),(L 52798 59 116),(L 52814 339 155).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch1.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch1.captured|]. split;[exact ExAluDispatch1.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch2.path,ExAluDispatch2.fresh,ExAluDispatch2.old,(L 236791 849 819),(L 52834 59 118),(L 52850 355 263).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch2.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch2.captured|]. split;[exact ExAluDispatch2.chosen|].
   vm_compute;repeat constructor;discriminate.
 - exists ExAluDispatch3.path,ExAluDispatch3.fresh,ExAluDispatch3.old,(L 236849 849 877),(L 52870 59 120),(L 52887 339 160).
   split;[exact (StqFastTypeQBHeldLaunch.setup _ ExAluDispatch3.connection)|].
   split;[vm_compute;auto|]. split;[reflexivity|]. split;[reflexivity|].
   split;[exact ExAluDispatch3.captured|]. split;[exact ExAluDispatch3.chosen|].
   vm_compute;repeat constructor;discriminate.
Qed.
Lemma pause d st u v: observed d st -> (u<4)%nat ->
 StqDataMerge.hit st v (feed (line u))=true -> ~priority st (line u) ->
 flag st (fire u)=false.
Proof.
 intros H U A X. 
 destruct u as [|[|[|[|u]]]];[| | | |lia].
 all: cbn [line nth priority] in X; apply not_false_iff_true in X.
 - exact (StqFastTypeQBHeldBlock0.no_issue _ _ H (grant25 _ _ _ H A) X).
 - exact (StqFastTypeQBHeldBlock1.no_issue _ _ H (grant22 _ _ _ H A) X).
 - exact (StqFastTypeQBHeldBlock2.no_issue _ _ H (grant20 _ _ _ H A) X).
 - exact (StqFastTypeQBHeldBlock3.no_issue _ _ H (grant18 _ _ _ H A) X).
Qed.
Lemma rewind init env s k q u p a f t x m b h :
 DutTrace.legal init env s q -> (k<q)%nat -> wired u p a f t x m b ->
 flag (fst(s k)) (fire u)=true ->
 (forall j,(k<j<q)%nat -> flag (fst(s j)) (fire u)=false) ->
 (forall j,(k<=j<q)%nat -> flag (fst(s j)) PhysicalGuard.running=true) ->
 0<=h<32 -> Z.testbit (word (fst(s q)) (id x)) h=true ->
 Z.testbit (StqWrite.cut (word (fst(s k)) (GprIqLayout.arg u)) 38 32) h=true /\
 (forall v,(k<=v<q)%nat -> StqFastTypeQBClear.cleared (fst(s v)) h=false).
Proof.
 intros L K (_&_&F&_&D&Q&E&_) A R Y B M.
 induction q as [|q IH];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as Lq.
 pose proof (StqFastTypeQBHeldBefore.power _ _ _ _ Lq (Y q ltac:(lia))) as P.
 pose proof (PrfEdge.running _ _ _ _ L (NpcDeepLifeWait.power _ _ _ _ Lq P)) as T.
 rewrite (StqFastTypeQBHeldMaskEdge.latched _ _ _ _ _ _ T D Q _ _ _ E B),F,andb_true_iff,negb_true_iff in M.
 destruct M as [M C]. destruct (Nat.eq_dec q k) as [->|Z].
 - rewrite A in M. split;[exact M|]. intros v V. replace v with k by lia. exact C.
 - rewrite (R q ltac:(lia)) in M.
   destruct (IH Lq ltac:(lia) ltac:(intros;apply R;lia) ltac:(intros;apply Y;lia) M) as [V W].
   split;[exact V|]. intros v I. destruct (Nat.eq_dec v q) as [->|];[exact C|apply W;lia].
Qed.
End PipelineCarryMask.
