From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutSelect HumaDutBus HumaDutStq HumaDutStqPack HumaDutStqUpdate HumaDutStqWrite
 HumaDutPack HumaDutEdge HumaDutInput HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgCheck HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray HumaDutLoadAddress.
Import Select ReadZero Bus Stq StqPack StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins LdOwnerUpdate
 ExLoadAgCheck ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
Module CsrPathIqLoadTag.
Definition captured st q:=grab st (ag (route q)) 11 7.
Definition destination st q:=word st (ff q 2) mod 128.
Definition test q :=
 let t:=route q in
 (id (dest t) =? ff q 2) && lineb cache (dest t) 7 true (slice (all_d t) 117 110 7).
Lemma all :forallb (fun i=>test (Z.of_nat i)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma latch q:0<=q<64 -> let t:=route q in id (dest t)=ff q 2 /\
 row_at cells (pg (dest t)) (ix (dest t))=Some (RV.Eqn (id (dest t)) 7 true None (RV.resize 7 (slice (all_d t) 117 110 7))).
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) all (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 apply andb_prop in T as [X Y]. split;[exact (proj1 (Z.eqb_eq _ _) X)|]. rewrite <-cached. exact (line_ok _ _ _ _ _ Y).
Qed.
Lemma nested x : cut (cut x 33 42) 35 7 = cut x 68 7.
Proof.
 unfold cut,bitSlice. rewrite Z.shiftr_land,Z.shiftr_shiftr by lia.
 change (Z.land (Z.land (Z.shiftr x 68) 127) 127 = Z.land (Z.shiftr x 68) 127).
 rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma nested_ag x : cut (cut x 8 10) 3 7 = cut x 11 7.
Proof.
 unfold cut,bitSlice. rewrite Z.shiftr_land,Z.shiftr_shiftr by lia.
 change (Z.land (Z.land (Z.shiftr x 11) 127) 127 = Z.land (Z.shiftr x 11) 127).
 rewrite <- Z.land_assoc. reflexivity.
Qed.
Lemma merged_field st t : cut (merged_bits st t) 110 7 = cut (word st (id (gate t))) 68 7.
Proof.
 unfold merged_bits. rewrite cut_split by lia.
 change (cut (parts (grab st (gate t) 33 42) (word st (id (extra t))) 42 34) 69 7 = cut (word st (id (gate t))) 68 7).
 rewrite cut_split by lia. apply nested.
Qed.
Lemma ag_field st t : cut (ag_bits st t) 68 7 = grab st (ag t) 11 7.
Proof. unfold ag_bits. rewrite cut_split by lia. apply nested_ag. Qed.
Lemma old_field st t : cut (old_bits st t) 68 7 = word st (id (dest t)) mod 128.
Proof.
 unfold old_bits. repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
 rewrite cut_zero by lia. reflexivity.
Qed.
Lemma gate_field start env snapshots j q :
 DutTrace.legal start env snapshots j -> 0<=q<64 ->
 let st := fst (snapshots j) in let t := route q in
 allocated st q = false ->
 cut (word st (id (gate t))) 68 7 = if accepted st q then captured st q else destination st q.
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
 unfold allocated in F. unfold st in F |- *. unfold t. rewrite Z,F. destruct (accepted _ _).
 - apply ag_field.
 - rewrite old_field. unfold destination. rewrite <- (proj1 (latch _ B)). reflexivity.
Qed.
Theorem on_trace start env snapshots j q :
 DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 word after (ff q 2) = if allocated st q then 0 else if accepted st q then captured st q else destination st q.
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
 destruct (fragment d st H _ 117 110 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C) as [N V].
 pose proof (U _ _ _ Z eq_refl eq_refl _ (resize_same d st 7 _ _ ltac:(lia) N V)) as P.
 cbn [RV.lhs] in P. fold after st in P. rewrite <- J. unfold word at 1. rewrite P.
 change (grab st (all_d t) 110 7 = if allocated st q then 0 else if accepted st q then captured st q else destination st q). unfold grab. fold st t in E. rewrite E.
 destruct (allocated st q) eqn:F;[reflexivity|]. rewrite merged_field.
 exact (gate_field _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B F).
Qed.
End CsrPathIqLoadTag.
