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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaNative HumaDutSelect HumaDutBus HumaDutStq HumaDutStqUpdate
 HumaDutStqWrite HumaDutPack HumaDutEdge HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgCheck HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray
 HumaDutLoadAddress.
Import Select Bus Stq StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins LdOwnerUpdate
 ExLoadAgCheck ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutInput.
Module PipelineLoadPaBus.
Definition target8 q:=pav (route q).
Definition target9 q:=pa (route q).
Definition arg q t w o:= let a:=t (route q) in lineb cache a w true (slice (all_d (route q)) 117 o w).
Definition test q:=(id (target8 q)=?ff q 8) && (id (target9 q)=?ff q 9)
 && arg q pav 1 74 && arg q pa 32 42.
Lemma all: forallb (fun n=>test (Z.of_nat n)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma latch q:0<=q<64 -> let t:=route q in id (pav t)=ff q 8 /\ id (pa t)=ff q 9 /\
 row_at cells (pg (pav t)) (ix (pav t))=Some (RV.Eqn (id (pav t)) 1 true None (RV.resize 1 (slice (all_d t) 117 74 1))) /\
 row_at cells (pg (pa t)) (ix (pa t))=Some (RV.Eqn (id (pa t)) 32 true None (RV.resize 32 (slice (all_d t) 117 42 32))).
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) all (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 unfold test,arg in T. rewrite !andb_true_iff,!Z.eqb_eq in T. destruct T as [[[X Y] U] V].
 split;[exact X|]. split;[exact Y|]. split;rewrite <-cached;apply line_ok;assumption.
Qed.
Lemma gate_bus start env snapshots j q :
 DutTrace.legal start env snapshots j -> 0<=q<64 ->
 let st := fst (snapshots j) in let t := route q in
 allocated st q = false ->
 word st (id (gate t)) = if accepted st q then ag_bits st t else old_bits st t.
Proof.
 intros L B st t F. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [X D]]].
 pose proof (input_ok _ B) as I. unfold input_test in I. fold t in I.
 destruct (D _ _ _ I) as [v [R E]].
 assert (N:good d st 75 (ref (unused t)) v).
 { exact (conj R (eq_trans (X _ _ _ I) E)). }
 destruct (LdOwnerPins.valid _ B) as [A _].
 pose proof (ExLoadAgPins.valid _ B) as T. unfold test in T. fold t in T.
 destruct T as (K & Ag & Dt & V & Pv & P & Fn & _ & _ & _ & _ & _ & _ & _ & J & M & G & _).
 assert (U:good d st 75 (ref (accept_d t)) (if accepted st q then ag_bits st t else old_bits st t)).
 { refine (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) (StqWrite.flagbit _ _ H _ K) _ _).
   - apply (LoadAddress.combine _ _ 10 65);try lia.
     + apply (fragment _ _ H);try lia;exact Ag.
     + apply (LoadAddress.combine _ _ 32 33);try lia.
       * apply (fragment _ _ H);try lia;exact Ag.
       * split;[lia|reflexivity].
   - apply (LoadAddress.combine _ _ 7 68);try lia.
     + apply (StqWrite.full _ _ H);try lia;assumption.
     + apply (LoadAddress.combine _ _ 35 33);try lia.
       * apply (LoadAddress.combine _ _ 3 32);try lia;apply (StqWrite.full _ _ H);try lia;assumption.
       * apply (LoadAddress.combine _ _ 1 32);try lia;apply (StqWrite.full _ _ H);try lia;assumption. }
 pose proof (Stq.result _ _ H _ _ _ _ G (proj2 (mux _ _ H _ _ _ _ _ _ _ _ _ _ G
    ltac:(lia) (StqWrite.flagbit _ _ H _ A) N U))) as Z.
 unfold allocated in F. unfold st,t in F |- *. rewrite Z,F. reflexivity.
Qed.

Theorem captured start env snapshots j q :
 DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 let t:=route q in let raw:=if allocated st q then 0 else word st (id (extra t)) in
 word after (ff q 8)=cut raw 33 1 /\ word after (ff q 9)=cut raw 1 32.
Proof.
 intros L B st after t raw. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (LdOwnerPins.valid _ B) as [A _].
 pose proof (ExLoadAgPins.valid _ B) as T. unfold test in T. fold t in T.
 destruct T as (_ & _ & _ & _ & _ & _ & _ & X & M & R & D & S & G & C & _ & _ & _ & Y & _).
 destruct (latch _ B) as (J&K&Z&Z0).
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

 destruct (fragment d st H _ 117 74 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C) as [N V].
 destruct (fragment d st H _ 117 42 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C) as [N0 V0].
 pose proof (U _ _ _ Z eq_refl eq_refl _ (resize_same d st 1 _ _ ltac:(lia) N V)) as P.
 pose proof (U _ _ _ Z0 eq_refl eq_refl _ (resize_same d st 32 _ _ ltac:(lia) N0 V0)) as P0.
 cbn [RV.lhs] in P,P0. fold after st t in P,P0. rewrite <-J,<-K. fold t. unfold word at 1 2. rewrite P,P0.
 change (grab st (all_d t) 74 1 = cut raw 33 1 /\ grab st (all_d t) 42 32=cut raw 1 32).
 unfold grab,raw. fold st t in E. rewrite E.
 destruct (allocated st q);[split;reflexivity|].
 unfold merged_bits. split;repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]);reflexivity.
Qed.
End PipelineLoadPaBus.
