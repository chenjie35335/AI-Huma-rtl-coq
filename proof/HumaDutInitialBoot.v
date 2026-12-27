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
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInputState HumaDutInputDistinct
 HumaDutInputDecl HumaDutFrame.
Module InitialBoot.
Import DutInitial InitialSweep.
Definition bindings xs : list (Z*State):= map (fun e => (RV.lhs e,zero e)) xs.
Lemma keys xs : map fst (bindings xs)=map RV.lhs xs.
Proof. unfold bindings. rewrite map_map. reflexivity. Qed.
Lemma filter_id {A} (f:A->bool) xs : (forall x, In x xs -> f x=true) -> filter f xs=xs.
Proof. induction xs as [|x xs IH];[reflexivity|]. intro H. cbn [filter]. rewrite (H x (or_introl eq_refl)),IH;[reflexivity|intros;apply H;now right]. Qed.
Lemma identity_filter xs : hfilter (map RV.lhs xs) (seed xs)=seed xs.
Proof.
 change (HMapStr (hfilterStr (map RV.lhs xs) (bindings xs))=HMapStr (bindings xs)).
 f_equal. unfold hfilterStr. apply filter_id. intros [k v] I. cbn [fst].
 destruct (existsb _ _) eqn:E;[reflexivity|]. assert (H:existsb (fun j=>vid_eqb k j) (map RV.lhs xs)=true);[|congruence]. apply existsb_exists. exists k. split;[rewrite <-keys;exact (in_map fst _ _ I)|apply vid_eqb_refl].
Qed.
Lemma disjoint (xs ys:list (Z*State)) :
 (forall k,In k (map fst xs) -> ~In k (map fst ys)) ->
 hupds (HMapStr xs) (HMapStr ys)=HMapStr (xs++ys).
Proof.
 intro D. cbn [hupds]. unfold hbinUStr. f_equal. f_equal.
 - induction xs as [|[k v] xs IH];[reflexivity|]. cbn [hbinUStr1].
   rewrite IH by (intros j J;apply D;now right).
   destruct (find _ _) as [[j w]|] eqn:F;[|reflexivity].
   apply find_some in F as [M E]. cbn [fst] in E. apply vid_eqb_eq in E. subst j.
   exfalso. exact (D k (or_introl eq_refl) (in_map fst _ _ M)).
 - unfold hbinUStr2. apply filter_id. intros [k v] I. cbn [fst]. apply negb_true_iff.
   destruct (existsb _ _) eqn:B;[|reflexivity].
   apply existsb_exists in B as [[j w] [J E]]. cbn [fst] in E.
   apply vid_eqb_eq in E. subst j. exfalso. exact (D k (in_map fst _ _ J) (in_map fst _ _ I)).
Qed.
Lemma starts m ins outs rows : ready m ins outs rows ->
 fst (boot ins rows)=seed (ins++DutTrace.regs rows).
Proof.
 intros (_ & A & B & C & _). unfold boot. cbn [fst]. rewrite !identity_filter.
 change (hupds (HMapStr (bindings ins)) (HMapStr (bindings (DutTrace.regs rows)))=seed (ins++DutTrace.regs rows)).
 rewrite disjoint;[unfold seed,bindings;now rewrite map_app|]. rewrite !keys.
 intros k J Q. apply (input_disjoint _ _ _ A C B k J).
 apply in_map_iff in Q as [e [<- E]]. apply in_map. apply in_or_app. left.
 exact (proj1 (proj1 (filter_In _ _ _) E)).
Qed.
Import Unique.
Lemma prior k j t : mem j (add k t)=true -> k=j \/ mem j t=true.
Proof.
 revert j t. induction k; intros [] [];cbn;try tauto;try congruence;
 intros H; apply IHk in H; destruct H. all: first [left;congruence|right;assumption].
Qed.
Lemma inserted xs t u : insert xs t=Some u ->
 forall j,mem j u=true -> In (Zpos j) (map RV.lhs xs) \/ mem j t=true.
Proof.
 revert t. induction xs as [|x xs IH];intros t E j J.
 - inversion E;subst. auto.
 - cbn [insert] in E. destruct (RV.lhs x) as [|k|] eqn:K;try discriminate.
   destruct (mem k t);[discriminate|].
   destruct (IH _ E _ J) as [Q|Q];[left;now right|].
   destruct (prior _ _ _ Q) as [<-|T];[left;now left|now right].
Qed.
Definition available d s t := forall k, mem k t=true -> exists v,Frame.rd d s (Zpos k)=Sret v.
Lemma provided m ins outs rows t : ready m ins outs rows ->
 insert (ins++DutTrace.regs rows) Leaf=Some t ->
 available (declsVModuleDecl m) (fst (boot ins rows)) t.
Proof.
 intros R E k P. rewrite (starts _ _ _ _ R).
 destruct (inserted _ _ _ E _ P) as [Q|Q].
 2: { exfalso. assert (X:forall j,mem j Leaf=false) by (intro j;induction j;cbn;auto). rewrite X in Q. discriminate. }
 destruct R as (M & I & O & C & _). unfold generated_module,packed_circuit in M.
 rewrite I,O in M. apply in_map_iff in Q as [e [<- J]].
 exists (zero e). rewrite Frame.read_eq.
 - exact (read_zero _ _ (proj1 (sound _ _ _ E)) J).
 - apply in_app_iff in J as [A|A].
   + exact (InputDecl.declared _ _ _ _ _ _ M C _ (in_map RV.lhs _ _ A)).
   + apply (circuit_domain _ _ _ _ _ _ M C e). left.
     exact (proj1 (proj1 (filter_In _ _ _) A)).
Qed.
End InitialBoot.
