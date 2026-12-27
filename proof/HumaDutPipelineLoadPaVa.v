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

From Huma Require Import HumaDutPipelineLoadPaBus HumaDutPipelineLoadPaAccept
 HumaDutExLoadAgHistory HumaDutStqDataReg HumaDutLdOwnerHistory.
Module PipelineLoadPaVa.
Definition test q:=(id (va (route q))=?ff q 21) && lineb cache (va (route q)) 32 true (slice (all_d (route q)) 117 75 32).
Lemma all: forallb (fun n=>test (Z.of_nat n)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma latch q:0<=q<64 -> let t:=route q in id (va t)=ff q 21 /\
 row_at cells (pg (va t)) (ix (va t))=Some (RV.Eqn (id (va t)) 32 true None (RV.resize 32 (slice (all_d t) 117 75 32))).
Proof.
 intro B. pose proof (proj1 (forallb_forall _ _) all (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as T. cbv beta in T. rewrite Z2Nat.id in T by lia.
 apply andb_prop in T as [X Y]. split;[exact (proj1 (Z.eqb_eq _ _) X)|]. rewrite <-cached. exact (line_ok _ _ _ _ _ Y).
Qed.
Lemma field st t : cut (merged_bits st t) 75 32 = cut (word st (id (gate t))) 33 32.
Proof.
 unfold merged_bits. repeat (rewrite cut_split by lia;cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
 change (cut (cut (word st (id (gate t))) 33 42) 0 32 = cut (word st (id (gate t))) 33 32).
 rewrite StqDataReg.nested by lia. reflexivity.
Qed.
Definition current st q:=word st (ff q 21) mod 2^32.
Theorem update start env snapshots j q :
 DutTrace.legal start env snapshots (S j) -> 0<=q<64 ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 allocated st q=false -> current after q = if accepted st q then PipelineLoadPaAccept.va st q else current st q.
Proof.
 intros L B st after F. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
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
 destruct (fragment d st H _ 117 75 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C) as [N V].
 pose proof (U _ _ _ Z eq_refl eq_refl _ (resize_same d st 32 _ _ ltac:(lia) N V)) as P.
 cbn [RV.lhs] in P. fold after st in P.
 unfold current at 1. rewrite <-J. unfold word at 1. rewrite P.
 change (grab st (all_d t) 75 32 mod 2^32 = if accepted st q then PipelineLoadPaAccept.va st q else current st q).
 unfold grab. fold st t in E. rewrite E,F,field.
 pose proof (PipelineLoadPaBus.gate_bus _ _ _ _ _ (DutEdge.previous _ _ _ _ L) B F) as Z0.
 fold st t in Z0. rewrite Z0. destruct (accepted st q).
 - unfold ag_bits. repeat (rewrite cut_split by lia;cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
   change (cut (grab st (ag t) 18 32) 0 32 mod 2^32=grab st (ag t) 18 32).
   rewrite cut_zero,Z.mod_mod by lia. apply Z.mod_small. unfold grab,cut.
   pose proof (bitSlice_bounds 18 (18+32) (word st (id (ag t)))) as P0. exact P0.
 - unfold old_bits. repeat (rewrite cut_split by lia;
      cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
   change (cut (word st (id (va t))) 0 32 mod 2^32=current st q). rewrite cut_zero,Z.mod_mod by lia. unfold t. rewrite J. reflexivity.
Qed.
Lemma retained init env s k q n a:
 DutTrace.legal init env s k -> 0<=q<64 -> ExLoadAgHistory.paired s k q n a ->
 current (fst(s k)) q=PipelineLoadPaAccept.va (fst(s a)) q.
Proof.
 intros L B [Y [N [A [D R]]]]. apply LdOwnerHistory.most_recent in Y as [_ [F V]].
 induction k as [|k IH];[lia|]. rewrite (update _ _ _ _ _ L B (V k ltac:(lia))).
 destruct (Nat.eq_dec a k) as [->|];[rewrite D;reflexivity|].
 rewrite (R k ltac:(lia)). apply IH;try lia;try (intros;first [apply V;lia|apply R;lia]).
 exact (DutEdge.previous _ _ _ _ L).
Qed.
End PipelineLoadPaVa.
