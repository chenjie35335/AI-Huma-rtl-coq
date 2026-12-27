From Coq Require Import List ZArith Bool PrimString Lia Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaRTLIL HumaCircuit.
From Huma Require Import HumaNative HumaDutTrace HumaNativeSweep.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.

(* The declaration table can be reasoned about structurally even when
   multiple pages drive unpacked arrays. No uniqueness premise is needed. *)
Definition covers (a : State) (ks : list Z) (b : State) :=
  HMapStrEmpty b /\ forall k, NS.declared a k \/ In k ks -> NS.declared b k.
Lemma covers_refl a : HMapStrEmpty a -> covers a [] a.
Proof. intros A. split; [exact A|]. intros k [D|[]]. exact D. Qed.
Lemma covers_app a b c xs ys :
  covers a xs b -> covers b ys c -> covers a (xs++ys) c.
Proof.
  intros [_ A] [S B]. split; [exact S|]. intros k D. rewrite in_app_iff in D. apply B. specialize (A k). tauto.
Qed.
Lemma declared_map xs k :
  NS.declared (HMapStr xs) k <-> In k (map fst xs).
Proof.
  unfold NS.declared. cbn [haccessO]. rewrite <- haccessV_In.
  destruct (haccessV xs k); [split; [discriminate|eauto]|].
  split; [intros [? H]; discriminate|congruence].
Qed.

Lemma extend_both a k :
  HMapStrEmpty a ->
  covers a [k] (hmergeL a (HMapStr [(k,HMapEmpty)])) /\
  covers a [k] (hupds a (HMapStr [(k,HMapEmpty)])).
Proof.
  destruct a as [| | |xs]; intro F; try contradiction.
  - assert (C : covers HMapEmpty [k] (HMapStr [(k,HMapEmpty)])).
    { split; [exact I|]. intros j [[v D]|M]; [discriminate|]. now apply declared_map. }
    exact (conj C C).
  - assert (S : forall j, In j (map fst xs) \/ In j [k] ->
        In j (map fst xs) \/ In j (map fst (hbinUStr2 xs [(k,HMapEmpty)]))).
    { intros j [M|[<-|[]]]; [now left|].
      unfold hbinUStr2. cbn [filter fst].
      destruct (existsb _ _) eqn:T.
      - left. apply existsb_exists in T as [[x v] [X D]].
        apply vid_eqb_eq in D. cbn in D. subst x. apply in_map_iff. exists (k,v). auto.
      - right. now left. }
    assert (U : map fst (hbinUStr1 hupds xs [(k,HMapEmpty)]) = map fst xs).
    { clear S F. induction xs as [|[j v] xs IH]; [reflexivity|]. cbn [hbinUStr1 map fst]. now rewrite IH. }
    split; (split; [exact I|]); intro j; cbn [hmergeL hupds]; rewrite !declared_map;
      unfold hbinUStr; rewrite map_app, in_app_iff; try rewrite U; exact (S j).
Qed.

Definition port_list ps := fold_right (@VAnsiPortDeclsCons Z) VAnsiPortDeclNil ps.
Lemma collect_ports {A : Type} dir (f : A -> Z * Z) (xs : list A) rest a :
  HMapStrEmpty a ->
  exists b, covers a (map (fun x => fst (f x)) xs) b /\
    declsVAnsiPortDecls (port_list (map (fun x => RV.port dir (f x)) xs ++ rest)) a =
    declsVAnsiPortDecls (port_list rest) b.
Proof.
  revert a. induction xs as [|x xs IH]; intros a F.
  - exists a. split; [apply covers_refl; exact F|reflexivity].
  - pose proof (proj1 (extend_both a (fst (f x)) F)) as A1.
    destruct (IH _ (proj1 A1)) as [b [C E]]. exists b. split; [exact (covers_app _ _ _ _ _ A1 C)|exact E].
Qed.

Lemma port_domain ins outs :
  exists b,
  declsVAnsiPortDecls (port_list
    (map (RV.port VPortDirectionInput) ins ++
     map (fun e => RV.port VPortDirectionOutput (RV.lhs e,RV.width e)) outs)) HMapEmpty = Sret b /\
  HMapStrEmpty b /\ forall e, In e outs -> NS.declared b (RV.lhs e).
Proof.
  destruct (collect_ports VPortDirectionInput (fun x => x) ins
    (map (fun e => RV.port VPortDirectionOutput (RV.lhs e,RV.width e)) outs)
    HMapEmpty I) as [a [A E]].
  destruct (collect_ports VPortDirectionOutput (fun e => (RV.lhs e,RV.width e)) outs
    [] a (proj1 A)) as [b [[B C] T]]. rewrite app_nil_r in T.
  exists b. split; [exact (eq_trans E T)|]. split; [exact B|].
  intros e M. apply C. right. apply in_map. exact M.
Qed.

Inductive collected : State -> list (@VModuleItem Z) -> State -> Prop :=
| EndItems d : collected d [] d
| MoreItems d i xs a b : declsVModuleItem i d = Sret a -> collected a xs b ->
                         collected d (i::xs) b.

Lemma collected_native d b items :
  collected d (NS.items items) b -> declsVModuleItems items d = Sret b.
Proof.
  revert d. induction items; intros d H; inversion H; subst; cbn [declsVModuleItems].
  - match goal with Q : collected _ [] _ |- _ => inversion Q; subst; assumption end.
  - match goal with E : declsVModuleItem _ _ = _ |- _ => rewrite E end. now apply IHitems.
Qed.

Lemma ignore_drive d clk e : declsVModuleItem (RV.drive clk e) d = Sret d.
Proof.
  unfold RV.drive. destruct (RV.clocked e);
    change (Sret (hupds d HMapEmpty) = (Sret d : trsOk State)); now rewrite hupds_empty.
Qed.

Lemma body_domain clk rows outs a :
  HMapStrEmpty a ->
  exists b, collected a (flat_map (NS.pair clk) rows ++ map (RV.drive clk) outs) b /\
    covers a (map RV.lhs rows) b.
Proof.
  revert a. induction rows as [|x xs IH]; intros a F.
  - exists a. split; [|exact (covers_refl _ F)].
    induction outs; [constructor|]. eapply MoreItems; [apply ignore_drive|assumption].
  - pose proof (proj2 (extend_both a (RV.lhs x) F)) as A.
    destruct (IH _ (proj1 A)) as [b [C D]].
    exists b. split; [|exact (covers_app _ _ _ _ _ A D)].
    cbn [flat_map NS.pair app]. eapply MoreItems; [reflexivity|].
    eapply MoreItems; [apply ignore_drive|exact C].
Qed.

Lemma circuit_domain clk ins outs ps rows m :
  RV.circuit clk ins outs ps = Some m ->
  unpack_pages ps = Some rows ->
  forall e, In e rows \/ In e outs -> NS.declared (declsVModuleDecl m) (RV.lhs e).
Proof.
  destruct outs as [|h tl]; [discriminate|].
  unfold RV.circuit. destruct (fold_right _ _ ps) as [body|] eqn:B; [|discriminate].
  intros M R e I. inversion M; subst m.
  destruct (port_domain ins (h::tl)) as [a [A [S P]]].
  destruct (body_domain clk rows (tl++[h]) a S) as [b [G [_ C]]].
  pose proof (NS.body_items _ _ _ _ _ R B) as T. rewrite NS.output_items in T.
  rewrite <- T in G. apply collected_native in G.
  unfold declsVModuleDecl. cbn [declsVParamPorts]. unfold port_list in A.
  cbn [map] in A. rewrite A,G. apply C. destruct I as [I|I]; [right; now apply in_map|left; now apply P].
Qed.

Local Opaque cells outputs inputs unpack_pages RV.circuit declsVModuleDecl.
Theorem layout_priority m ins outs rows :
  generated_module = Some m -> unpack_pages inputs = Some ins ->
  unpack_pages outputs = Some outs -> unpack_pages cells = Some rows ->
  forall i, (17 <= i <= 70)%nat -> NS.layout (declsVModuleDecl m) i.
Proof.
  intros M I O R i L.
  unfold generated_module, packed_circuit in M. rewrite I,O in M.
  pose proof (circuit_domain _ _ _ _ _ _ M R) as D.
  pose proof (pairs_exact i L) as H.
  unfold NS.layout, tagged in *.
  destruct (pin_pair i) as [[[[[[p n] k] g] v] e]|]; [|contradiction].
  destruct H as [_ [K V]]. split.
  - exact (D (eqn k e) (or_introl (NS.row_in _ _ _ _ _ R K))).
  - exact (D (eqn v (node k)) (or_intror (NS.row_in _ _ _ _ _ O V))).
Qed.
Print Assumptions layout_priority.
