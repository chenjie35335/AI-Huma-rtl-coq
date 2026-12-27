From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
From Huma Require Import HumaDutDecode HumaDutAudit HumaDutInputDistinct HumaDutRetire
 HumaDutPages0 HumaDutPages1 HumaDutPages2 HumaDutPages3 HumaDutPages4
 HumaDutPages5 HumaDutPages6 HumaDutPages7.
Module DutInitial.
Definition sized e := 0<=RV.width e.
Lemma token c m n s t : 0<=n -> Forall sized (snd s) -> RV.token c m n s = Some t ->
 Forall sized (snd t).
Proof.
 destruct s as [es rows]. intros N W E. unfold RV.token in E.
 repeat match type of E with
 | context [match ?q with _ => _ end] => destruct q; try discriminate
 end; inversion E; subst; cbn [snd] in *; try exact W;
 constructor. all: first [exact N|exact W].
Qed.
Lemma digit c : 0<=RV.digit c.
Proof. unfold RV.digit. repeat match goal with |- context[if ?b then _ else _] => destruct b end;lia. Qed.
Lemma scan p fuel i m n s xs :
 0<=n -> Forall sized (snd s) -> RV.scan p fuel i m n s = Some xs -> Forall sized xs.
Proof.
 revert i m n s. induction fuel as [|f IH]; intros i m n s N W E.
 - destruct s as [[|a es] rows]; inversion E; subst.
   rewrite rev_append_rev, app_nil_r. now apply Forall_rev.
 - cbn [RV.scan] in E.
   do 3 (match type of E with
   | context [if ?b then _ else _] => destruct b;
      [eapply IH; [|exact W|exact E];pose proof (digit (PrimString.get p i));lia|]
   end).
   destruct (RV.token _ _ _ _) eqn:T; [|discriminate].
   eapply IH; [|eapply token; [exact N|exact W|exact T]|exact E];lia.
Qed.
Lemma widths ps xs : unpack_pages ps = Some xs -> Forall sized xs.
Proof.
 Local Transparent unpack_pages.
 unfold unpack_pages. revert xs. induction ps as [|p ps IH]; intros xs E.
 - inversion E; constructor.
 - cbn [fold_right] in E. destruct (RV.decode p) eqn:D; [|discriminate].
   destruct (fold_right _ _ ps); [|discriminate]. inversion E; subst.
   apply Forall_app. split; [eapply scan; [ | |exact D];[lia|constructor]|now apply IH].
Qed.
Definition bits w : State := HMapBits (Build_SZ 0 w false).
Definition table w (xs:list nat) : State := HMapArr (map (fun i => (Z.of_nat i,bits w)) xs).
Lemma lookup_table w xs i : 0<=i<4096 -> In (Z.to_nat i) xs ->
 hselect (table w xs) (Build_SZ i 12 false) = bits w.
Proof.
 intros B.
 change (In (Z.to_nat i) xs ->
  hselectA (map (fun j => (Z.of_nat j,bits w)) xs) (i mod 4096)=bits w).
 rewrite Z.mod_small by lia. induction xs as [|j xs IH];[contradiction|].
 cbn [hselectA map]. destruct (i=?Z.of_nat j) eqn:E;[reflexivity|].
 apply Z.eqb_neq in E. intros [A|A];[lia|now apply IH].
Qed.
Definition zero e :=
 match RV.address e with
 | None => bits (RV.width e)
 | Some _ => table (RV.width e) (seq 0 4096)
 end.
Definition seed xs : State := HMapStr (map (fun e => (RV.lhs e,zero e)) xs).
Lemma read_zero xs e : NoDup (map RV.lhs xs) -> In e xs ->
 sfind (RV.lhs e) (seed xs)=Sret (zero e).
Proof.
 unfold seed,sfind. cbn [hfind hmove haccessO].
 induction xs as [|a xs IH];[contradiction|]. intros N E.
 inversion N as [|? ? D T];subst. cbn [map haccessV].
 destruct E as [->|E].
 - now rewrite vid_eqb_refl.
 - destruct (vid_eqb _ _) eqn:B;[|exact (IH T E)].
   apply vid_eqb_eq in B. exfalso. apply D. rewrite <-B. now apply in_map.
Qed.
Lemma defined_zero xs e : NoDup (map RV.lhs xs) -> sized e -> In e xs ->
 DutTrace.defined (seed xs) e.
Proof.
 intros N W E. pose proof (read_zero xs e N E) as H.
 assert (B:0<=0<2^RV.width e) by (split;[lia|apply Z.pow_pos_nonneg;[lia|exact W]]).
 unfold DutTrace.defined,zero in *. destruct (RV.address e).
 - eexists. split;[exact H|]. intros i I. exists 0. split;[exact B|].
   apply lookup_table;[exact I|]. apply in_seq. lia.
 - exists 0. exact (conj B H).
Qed.
Lemma nodup_left (xs ys:list RV.equation) :
 NoDup (map RV.lhs (xs++ys)) -> NoDup (map RV.lhs xs).
Proof.
 rewrite map_app. induction (map RV.lhs xs) as [|a xs' IH];[constructor|].
 intro H. inversion H;subst. constructor;[intro I;apply H2;apply in_or_app;now left|auto].
Qed.
Lemma nodup_filter (f:RV.equation->bool) xs : NoDup (map RV.lhs xs) ->
 NoDup (map RV.lhs (filter f xs)).
Proof.
 induction xs as [|x xs IH];[constructor|]. intros N.
 inversion N as [|? ? D T];subst. cbn [filter]. destruct (f x);[|exact (IH T)].
 constructor;[|exact (IH T)]. intro I. apply in_map_iff in I as [e [K I]].
 apply D. rewrite <-K. apply in_map. exact (proj1 (proj1 (filter_In _ _ _) I)).
Qed.
Local Opaque inputs outputs cells unpack_pages seed.
Definition ready m ins outs rows :=
 generated_module=Some m /\ unpack_pages inputs=Some ins /\
 unpack_pages outputs=Some outs /\ unpack_pages cells=Some rows /\
 Forall (DutTrace.defined (seed (DutTrace.regs rows))) (DutTrace.regs rows) /\
 Forall (DutTrace.defined (seed ins)) ins /\ DutTrace.signal (seed ins) reset_n_id 1 0.
Local Transparent cells.
Lemma decoded : exists m ins outs rows,
 generated_module=Some m /\ unpack_pages inputs=Some ins /\
 unpack_pages outputs=Some outs /\ unpack_pages cells=Some rows.
Proof.
 destruct dut_has_native_module as [m M]. pose proof M as H.
 unfold generated_module,packed_circuit in H.
 destruct (unpack_pages inputs) as [ins|] eqn:I;[|discriminate].
 destruct (unpack_pages outputs) as [outs|] eqn:O;[|discriminate].
 assert (C:forallb valid_page cells=true).
 { unfold cells. repeat rewrite forallb_app.
   rewrite pages_0_decode,pages_1_decode,pages_2_decode,pages_3_decode,
     pages_4_decode,pages_5_decode,pages_6_decode,pages_7_decode. reflexivity. }
 destruct (decoded_list cells C) as (rows & R & _).
 exists m,ins,outs,rows. exact (conj M (conj eq_refl (conj eq_refl R))).
Qed.
Local Opaque cells.
Theorem initialized : exists m ins outs rows, ready m ins outs rows.
Proof.
 destruct decoded as (m & ins & outs & rows & M & I & O & R).
 pose proof (nodup_left _ _ (io_unique _ _ I O)) as Ni.
 pose proof (nodup_filter RV.clocked _ (nodup_left _ _ (dut_unique _ _ R O))) as Nr.
 exists m,ins,outs,rows. refine (conj M (conj I (conj O (conj R _)))).
 split.
 - apply Forall_forall. intros e E. apply defined_zero;[exact Nr| |exact E].
   apply (proj1 (Forall_forall _ _) (widths _ _ R)).
   exact (proj1 (proj1 (filter_In _ _ _) E)).
 - split.
   + apply Forall_forall. intros e E. apply defined_zero;[exact Ni| |exact E].
     exact (proj1 (Forall_forall _ _) (widths _ _ I) e E).
   + split;[change (0<=0<2);lia|]. exact (read_zero _ _ Ni (NS.row_in _ _ _ _ _ I Retire.reset_row)).
Qed.
End DutInitial.
