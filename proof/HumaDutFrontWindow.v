From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied HumaDutMatchDecodeBus HumaDutResetPropagate HumaDutResetEval HumaDutResetZero HumaDutExDivTrace HumaDutExDivZero.
From Huma Require Import HumaDutFrontOrigin HumaDutFrontTail HumaDutMatchFtqRead HumaDutMatchPath.
From Huma Require Import HumaDutFrontSweep.
Module FrontWindow.
Import MatchFront MatchDecodeBus FrontSweep.
(* A redirect can rewind inside the known interval. Keep its surviving
   prefix. A fully initialized RAM stays initialized even over reset. *)
Definition rewind x y := (x-y) mod 64.
Definition step st y n :=
 if n =? 64 then 64 else
 if MatchFtqBus.enabled st && (y =? (tail st+1) mod 64)
 then n+1 else Z.max 0 (n-rewind (tail st) y).
Fixpoint depth s j :=
 match j with
 | O => 0
 | S k => if Nat.eqb k O then 0 else step (cycle s k) (tail (cycle s j)) (depth s k)
 end.
Lemma range s j : 0<=depth s j<=64.
Proof.
 induction j as [|j IH];[cbn;lia|]. cbn [depth]. destruct (Nat.eqb j O);[lia|].
 unfold step,rewind. destruct (_ =? 64) eqn:F;[lia|]. apply Z.eqb_neq in F.
 destruct (_ && _);[lia|]. pose proof (Z.mod_pos_bound (tail (cycle s j)-tail (cycle s (S j))) 64 ltac:(lia)). lia.
Qed.
Lemma turn x y a :
 (y-a) mod 64=(x-(a+rewind x y)) mod 64.
Proof.
 unfold rewind. replace (x-(a+(x-y) mod 64)) with (x-a-(x-y) mod 64) by lia.
 rewrite Zminus_mod_idemp_r by lia. f_equal. lia.
Qed.
Lemma covers init env s j : DutTrace.legal init env s j -> forall a,0<a<=depth s j ->
 known s j ((tail (cycle s j)-a) mod 64).
Proof.
 induction j as [|j IH];intros L a A;[cbn [depth] in A;lia|].
 specialize (IH (DutEdge.previous _ _ _ _ L)).
 cbn [depth] in A. destruct (Nat.eqb j O) eqn:B;[lia|]. apply Nat.eqb_neq in B.
 set (x:=tail (cycle s j)) in *. set (y:=tail (cycle s (S j))) in *.
 unfold step in A. fold x in A.
 assert (D:0<=rewind x y<64) by (apply Z.mod_pos_bound;lia).
 destruct (depth s j =? 64) eqn:M.
 - apply Z.eqb_eq in M. apply extend.
   set (b:=64-((y-a)-x) mod 64).
   assert (P:0<b<=depth s j) by (unfold b;pose proof (Z.mod_pos_bound ((y-a)-x) 64 ltac:(lia));lia).
   replace ((y-a) mod 64) with ((x-b) mod 64);[exact (IH b P)|].
   unfold b. pose proof (Z.div_mod ((y-a)-x) 64 ltac:(lia)).
   replace (x-(64-((y-a)-x) mod 64)) with (y-a+(-1-((y-a)-x)/64)*64) by lia.
   now rewrite Z.mod_add by lia.
 - destruct (MatchFtqBus.enabled (cycle s j) && (y =? (x+1) mod 64)) eqn:C.
   + apply andb_true_iff in C as [E T]. apply Z.eqb_eq in T.
     rewrite T,Zminus_mod_idemp_l by lia.
     destruct (Z.eq_dec a 1) as [->|N].
     * exists j. split;[lia|]. unfold MatchFtqEdge.writes. rewrite E,Z.add_simpl_r.
       fold x. apply andb_true_iff. split;[reflexivity|]. apply Z.eqb_eq.
       destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
       apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H 255825 6 862 1093 ltac:(vm_compute;auto))).
     * replace (x+1-a) with (x-(a-1)) by lia. apply extend. apply IH;lia.
   + rewrite (turn x y a). apply extend. apply IH;lia.
Qed.
Definition recent s j q := 64-(q-tail (cycle s j)) mod 64 <= depth s j.
Theorem included init env s j q : DutTrace.legal init env s j ->
 0<=q<64 -> recent s j q -> known s j q.
Proof.
 intros L Q A. unfold recent in A. set (x:=tail (cycle s j)) in *.
 pose proof (Z.mod_pos_bound (q-x) 64 ltac:(lia)).
 pose proof (covers _ _ _ _ L (64-(q-x) mod 64) ltac:(lia)) as K. fold x in K.
 replace (x-(64-(q-x) mod 64)) with (q+(-1-(q-x)/64)*64) in K
   by (pose proof (Z.div_mod (q-x) 64 ltac:(lia));lia).
 rewrite Z.mod_add,Z.mod_small in K by lia. exact K.
Qed.
Lemma dominates init env s j : DutTrace.legal init env s j -> span env s j<=depth s j.
Proof.
 induction j as [|j IH];intro L;[cbn;lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P. specialize (IH P).
 pose proof (range s (S j)) as R. cbn [span]. destruct (regular env s j) eqn:D;[|lia].
 unfold regular in D. apply andb_true_iff in D as [D X]. apply andb_true_iff in D as [A F].
 apply negb_true_iff in F,X.
 assert (B:Nat.eqb j O=false).
 { apply Nat.eqb_neq. intros ->. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ Z] & _).
   unfold powered,flag,word in A. change (sfind 2 (env O)=value 1 0) in Z. rewrite Z in A. discriminate. }
 pose proof (FrontTail.update _ _ _ _ L) as T.
 change (tail (cycle s (S j))=if powered (env j) then FrontTail.next (cycle s j) else 0) in T.
 unfold FrontTail.next in T. rewrite A,F,X in T.
 cbn [depth]. rewrite B. unfold step. rewrite T.
 destruct (depth s j =? 64);[lia|]. destruct (MatchFtqBus.enabled (cycle s j)).
 - change (Z.b2z true) with 1. rewrite Z.eqb_refl,andb_true_r. lia.
 - change (Z.b2z false) with 0. rewrite andb_false_l. unfold rewind.
   rewrite !Z.add_0_r,Zminus_mod_idemp_r,Z.sub_diag,Zmod_0_l by lia. lia.
Qed.
Lemma permanent s t j : (t<=j)%nat -> depth s t=64 -> depth s j=64.
Proof.
 induction 1;intro E;[exact E|]. specialize (IHle E).
 cbn [depth]. destruct (Nat.eqb m O) eqn:B.
 - apply Nat.eqb_eq in B. subst m. discriminate.
 - unfold step. now rewrite IHle,Z.eqb_refl.
Qed.
Lemma swept init env s j q : DutTrace.legal init env s j -> full env s j -> recent s j q.
Proof.
 intros L [t [T E]]. pose proof (dominates _ _ _ _ (MatchPath.earlier _ _ _ _ t L T)).
 pose proof (range s t). unfold recent. rewrite (permanent s _ _ T ltac:(lia)).
 pose proof (Z.mod_pos_bound (q-tail (cycle s j)) 64 ltac:(lia)). lia.
Qed.
End FrontWindow.
