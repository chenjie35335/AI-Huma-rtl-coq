From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutResetPropagate HumaDutExAluTree HumaDutReadZero HumaDutExMulMask HumaDutSelect HumaDutPack HumaDutExAluLogic HumaDutExMulWinner HumaDutStqFastTypeQBHeldCone HumaDutStqFastTypeQBHeldPair.
Module StqFastTypeQBHeldBridge.
Import Frame NativeStore Bus ExDivZero Unique ResetZero ReadZero LoadLogic.

Import StqFastTypeQBHeldCone StqFastTypeQBHeldPair.
Definition in_keys p:=[id (ctl p);id (operand p);id (a0 p);id (a5 p);id (b0 p)].
Definition out_keys p:=[id (result p);id (upper p)].
Definition pre t xs:=fold_left mark xs t.
Definition latched st after ks:=forall k, In k ks -> word after k=word st k.
Lemma enter t st after ks : agree st after t -> forallb (marked t) ks=true -> latched st after ks.
Proof.
 intros A B k K. apply A. exact (proj1 (forallb_forall _ _) B _ K).
Qed.
Lemma cross d st e after p :
 observed d st -> observed e after -> Bus.routed d st -> Bus.routed e after ->
 wired p -> latched st after (in_keys p) -> latched st after (out_keys p).
Proof.
 intros H J I G W T.
 destruct (combine _ _ H I p W) as [A B]. destruct (combine _ _ J G p W) as [C D].
 unfold latched,out_keys. intros k [<-|[<-|[]]].
 - rewrite A,C. unfold answer,ExAluLogic.ctlbit,ExAluTree.signal,ExAluLogic.ct,low.
   cbn [pick t key offset].
   rewrite (T (id (ctl p)) ltac:(unfold in_keys;simpl;auto 8)),
     (T (id (operand p)) ltac:(unfold in_keys;simpl;auto 8)),
     (T (id (a0 p)) ltac:(unfold in_keys;simpl;auto 8)),
     (T (id (a5 p)) ltac:(unfold in_keys;simpl;auto 8)). reflexivity.
 - rewrite B,D. unfold high,ExAluLogic.ctlbit,ExAluTree.signal,ExAluLogic.ct.
   cbn [pick t key offset].
   rewrite (T (id (ctl p)) ltac:(unfold in_keys;simpl;auto 8)),
     (T (id (b0 p)) ltac:(unfold in_keys;simpl;auto 8)). reflexivity.
Qed.
Definition check m p leaves first last y:=
 let t:=pre Leaf leaves in let t1:=pre t first in let t2:=pre t1 (out_keys p) in
 StqFastTypeQBHeldCone.run m t first && forallb (marked t1) (in_keys p) &&
 StqFastTypeQBHeldCone.run m t2 last && marked (pre t2 last) y.
Theorem stable d st e after m p leaves first last y:
 observed d st -> observed e after -> Bus.routed d st -> Bus.routed e after ->
 consistent m -> wired p -> check m p leaves first last y=true ->
 latched st after leaves -> word after y=word st y.
Proof.
 intros H J I G V W A K. unfold check in A. rewrite !andb_true_iff in A.
 destruct A as [[[F L] T] B].
 pose proof (prepend _ _ _ _ (StqFastTypeQBHeldCone.empty st after) K) as E.
 pose proof (StqFastTypeQBHeldCone.sweep _ _ _ _ _ H J V _ _ E F) as D.
 pose proof (prepend _ _ _ _ D (cross _ _ _ _ p H J I G W (enter _ _ _ _ D L))) as M.
 exact (StqFastTypeQBHeldCone.sweep _ _ _ _ _ H J V _ _ M T y B).
Qed.

End StqFastTypeQBHeldBridge.
