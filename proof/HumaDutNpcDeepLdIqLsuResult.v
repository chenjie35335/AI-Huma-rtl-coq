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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutSelect HumaDutBus HumaDutStq HumaDutStqUpdate
 HumaDutStqWrite HumaDutPack HumaDutEdge HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgCheck HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray
 HumaDutLoadAddress.
Import Select ReadZero Bus Stq StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins
 LdOwnerUpdate ExLoadAgCheck ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutNpcDeepLdDefer.
Module NpcDeepLdIqLsuResult.
Definition value st q:=word st (ff q 12).
Definition target q:=let l:=NpcDeepLdDefer.lookup q 12 in Stq.Pin (ReadZero.id l) (ReadZero.page l) (ReadZero.idx l).
Definition test q :=
 let t:=route q in
 (id (target q) =? ff q 12) && lineb cache (target q) 32 true (slice (all_d t) 117 7 32).
Lemma all :forallb (fun i=>test (Z.of_nat i)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma latch q:0<=q<64 -> let t:=route q in id (target q)=ff q 12 /\
 row_at cells (pg (target q)) (ix (target q))=Some (RV.Eqn (id (target q)) 32 true None (RV.resize 32 (slice (all_d t) 117 7 32))).
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) all (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 apply andb_prop in T as [X Y]. split;[exact (proj1 (Z.eqb_eq _ _) X)|]. rewrite <-cached. exact (line_ok _ _ _ _ _ Y).
Qed.

Lemma field st t : cut (merged_bits st t) 7 32 = word st (id (result_d t)) mod 2^32.
Proof.
 unfold merged_bits. repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
 apply cut_zero;lia.
Qed.
Theorem on_trace start env snapshots j q :
 DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 value after q = if allocated st q then 0 else word st (id (result_d (route q))).
Proof.
 intros L B st after. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (LdOwnerPins.valid _ B) as [A _].
 pose proof (ExLoadAgPins.valid _ B) as T. unfold test in T. set (t:=route q) in *.
 destruct T as (_ & _ & _ & _ & _ & _ & _ & X & M & R & D & S & G & C & _ & _ & _ & Y & _).
 destruct (latch _ B) as [J Z].
 assert (W : good d st 117 (ref (all_d t)) (if allocated st q then 0 else merged_bits st t)).
 { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ Y ltac:(lia) (StqWrite.flagbit _ _ H _ A) _ _).
   - split;[lia|reflexivity].
   - apply (LoadAddress.combine _ _ 76 41);try lia.
     + apply (LoadAddress.combine _ _ 42 34);try lia.
       * apply (fragment _ _ H);try lia;assumption.
       * apply (StqWrite.full _ _ H);try lia;assumption.
     + apply (LoadAddress.combine _ _ 2 39);try lia.
       * apply (LoadAddress.combine _ _ 1 1);try lia;apply (StqWrite.full _ _ H);try lia;assumption.
       * apply (LoadAddress.combine _ _ 32 7);try lia;apply (StqWrite.full _ _ H);try lia;assumption. }
 pose proof (Stq.result _ _ H _ _ _ _ Y (proj2 W)) as E.
 destruct (fragment d st H _ 117 7 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C) as [N V].
 pose proof (U _ _ _ Z eq_refl eq_refl _ (resize_same d st 32 _ _ ltac:(lia) N V)) as P.
 cbn [RV.lhs] in P. fold after st in P. unfold value. rewrite <- J. unfold word at 1. rewrite P.
 change (grab st (all_d t) 7 32 = if allocated st q then 0 else word st (id (result_d (route q)))). unfold grab. fold st t in E. rewrite E.
 destruct (allocated st q);[reflexivity|]. rewrite field.
 exact (Z.mod_small _ _ (proj1 (StqWrite.full _ _ H _ 32 ltac:(lia) D))).
Qed.
End NpcDeepLdIqLsuResult.
