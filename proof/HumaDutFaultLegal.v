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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutWbRobMask HumaDutStqFastTypeQIdCert HumaDutReadZero.
From Huma Require Import HumaDutRdPlan.
Local Opaque RdLookup.lookup RdPlan.rows.
Module FaultLegal.
Record link := Link { dst:Z; page:nat; off:nat; ctl:Z; p:nat; n:nat }.
Definition head xs := match xs with []=>215669 | h::_=>dst h end.
Fixpoint valid xs : Prop :=
 match xs with
 | [] => True
 | h::tl => located (p h) (n h) (ctl h) 1 /\
  row_at cells (page h) (off h)=Some (eqn (dst h) (VExprCond (node (ctl h)) (RV.lit 1 0) (node (head tl)))) /\ valid tl
 end.
Definition route := [
 Link 216342 427 710 209387 198 110;
 Link 216327 424 9 209402 198 111;
 Link 216317 419 84 209404 198 112;
 Link 216306 417 193 209413 198 113;
 Link 216291 415 859 209426 198 114;
 Link 216283 413 6 209427 198 115;
 Link 216272 406 657 209438 198 116;
 Link 216262 403 367 209449 198 117;
 Link 216246 399 228 209462 198 118;
 Link 216236 393 132 209471 198 119;
 Link 216226 391 714 209472 198 120;
 Link 216211 389 119 209487 198 121;
 Link 216203 387 236 209496 198 122;
 Link 216192 384 1211 209511 198 123;
 Link 216182 383 797 209517 198 124;
 Link 216167 381 629 209522 198 125;
 Link 216157 380 254 209537 198 126;
 Link 216147 378 69 209540 198 127;
 Link 216132 365 169 209545 198 128;
 Link 216124 360 568 209562 198 129;
 Link 216113 360 136 209564 198 130;
 Link 216103 359 137 209569 198 131;
 Link 216088 358 375 209585 198 132;
 Link 216077 357 385 209587 198 133;
 Link 216067 356 373 209593 198 134;
 Link 216052 355 552 209608 198 135;
 Link 216044 352 413 209610 198 136;
 Link 216033 348 595 209617 198 137;
 Link 216022 346 535 209631 198 138;
 Link 216007 343 491 209633 198 139;
 Link 215997 339 655 209642 198 140;
 Link 215987 335 173 209655 198 141;
 Link 215972 330 103 209656 198 142;
 Link 215964 325 539 209667 198 143;
 Link 215953 323 274 209679 198 144;
 Link 215943 318 428 209680 198 145;
 Link 215928 309 323 209693 198 146;
 Link 215918 306 553 209702 198 147;
 Link 215908 302 882 209703 198 148;
 Link 215893 298 1106 209719 198 149;
 Link 215885 296 574 209726 198 150;
 Link 215874 295 255 209729 198 151;
 Link 215864 288 249 209169 198 102;
 Link 215848 287 149 209176 198 103;
 Link 215838 286 89 209190 198 104;
 Link 215828 279 562 209193 198 105;
 Link 215813 278 705 209204 198 106;
 Link 215805 277 143 209215 198 107;
 Link 215793 270 478 209216 198 108;
 Link 215783 269 645 209231 198 109;
 Link 215768 268 528 209744 198 152;
 Link 215758 268 154 209749 198 153;
 Link 215748 267 731 209754 198 154;
 Link 215733 266 190 209769 198 155;
 Link 215725 251 355 209772 198 156;
 Link 215714 250 409 209777 198 157;
 Link 215704 247 383 209793 198 158;
 Link 215689 246 118 211242 198 159;
 Link 215679 221 684 211821 198 160].
Fixpoint verify (f:WbRobMask.lookup_fn) xs:=
 match xs with []=>true |h::tl=>
 match f (p h) (n h),f (page h) (off h) with
 | Some (RV.Eqn k 1 _ None _),Some (RV.Eqn j 1 false None e)=>
 (k=?ctl h) && (j=?dst h) && StqFastTypeQIdCert.same e
 (RV.resize 1 (VExprCond (node (ctl h)) (RV.lit 1 0) (node (head tl)))) && verify f tl
 | _,_=>false end end.
Lemma verified ps xs:verify (WbRobMask.cache ps) xs=true -> valid xs.
Proof.
 induction xs as [|h tl IH];cbn [verify valid];[auto|].
 rewrite !WbRobMask.cache_ok. unfold located.
 destruct (row_at cells (p h) (n h)) as [[k [|[a|a|]|] c [z|] x]|];try discriminate.
 destruct (row_at cells (page h) (off h)) as [[j [|[b|b|]|] [] [u|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[[-> ->] E] T].
 rewrite (StqFastTypeQIdCert.sound _ _ E). repeat split;try reflexivity;exact (IH T).
Qed.
Lemma wired : valid route.
Proof. apply (verified [427;198;424;419;417;415;413;406;403;399;393;391;389;387;384;383;381;380;378;365;360;359;358;357;356;355;352;348;346;343;339;335;330;325;323;318;309;306;302;298;296;295;288;287;286;279;278;277;270;269;268;267;266;251;250;247;246;221]%nat). vm_compute;reflexivity. Qed.
Definition keys xs := map ctl xs ++ [211834].
Definition selectors:=keys route.
Lemma subset : incl (map NoWrite.pin NoWrite.entries) selectors.
Proof.
 assert (A:forallb (fun k=>existsb (Z.eqb k) selectors) (map NoWrite.pin NoWrite.entries)=true) by (vm_compute;reflexivity).
 intros k P. apply (proj1 (forallb_forall _ _) A) in P.
 apply existsb_exists in P as [x [I E]]. apply Z.eqb_eq in E. now subst.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma tail : PhysicalGuard.read d st 215669 (negb (flag st 211834)).
Proof.
 pose proof (tap_bit _ _ H 211834 198 161 ltac:(vm_compute;auto)) as X.
 apply (compute _ _ H 215669 1 217 164 (VExprCond (node 211834) (RV.lit 1 0) (RV.lit 1 1)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X.
 rewrite X. destruct (flag st 211834);reflexivity.
Qed.

Lemma chain xs : valid xs ->
 PhysicalGuard.read d st (head xs) (negb (existsb (flag st) (keys xs))).
Proof.
 induction xs as [|h tl IH].
 - intro. change (PhysicalGuard.read d st 215669 (negb (flag st 211834 || false))).
   rewrite orb_false_r. exact tail.
 - intros [P [R V]].
   change (PhysicalGuard.read d st (dst h) (negb (flag st (ctl h) || existsb (flag st) (keys tl)))).
   rewrite negb_orb. exact (gate_drop _ _ H _ _ _ _ _ _ _ R (tap_bit _ _ H _ _ _ P) (IH V)).
Qed.
Lemma arithmetic : GprPositiveLookup.encoding (word st 209152) -> PhysicalGuard.read d st 216342 false.
Proof.
 intro K. pose proof (GprPositiveLookup.selected st _ K) as D.
 destruct (RdLookup.source st (word st 209152)) as [v|] eqn:V; [|contradiction].
 unfold RdLookup.source in V. pose proof (RdLookup.enabled d st H v RdPlan.rows RdLookup.subset V) as X.
 apply existsb_exists in X as [k [P Q]].
 assert (B:existsb (flag st) (keys route)=true).
 { apply existsb_exists. exists k. exact (conj (subset _ P) Q). }
 pose proof (chain route wired) as R. rewrite B in R. exact R.
Qed.
End Circuit.
End FaultLegal.
