From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutResultCheck HumaDutShiftCheck.

From Huma Require Import HumaDutExLoadAgPath.

Module PipelineAgMask.
Import ExLoadAgPath.
Definition source i:=nth i [(L 129244 308 15);(L 129245 312 229);(L 129246 320 152);(L 129247 324 135);(L 129248 328 368);(L 129249 333 63);(L 129250 338 183);(L 129251 342 301);(L 129252 345 242);(L 129253 348 145);(L 129254 352 112);(L 129255 355 255);(L 129256 356 147);(L 129257 357 297);(L 129258 358 123);(L 129259 359 84);(L 129260 360 82);(L 129261 360 449);(L 129262 365 109);(L 129264 378 19);(L 129265 380 144);(L 129266 381 576);(L 129267 383 743);(L 129268 384 209);(L 129269 386 191);(L 129270 388 242);(L 129271 391 369);(L 129272 392 801);(L 129273 395 559);(L 129275 403 216);(L 129276 406 500);(L 129277 411 539);(L 129278 415 705);(L 129279 417 39);(L 129280 418 655);(L 129281 420 517);(L 129282 427 554);(L 129283 431 220);(L 129284 433 452);(L 129286 436 760);(L 129287 440 478);(L 129288 443 412);(L 129289 447 385);(L 129290 451 176);(L 129291 451 776);(L 129292 452 809);(L 129293 455 248);(L 129294 456 850);(L 129295 458 350);(L 129297 463 207);(L 129298 465 202);(L 129299 467 361);(L 129300 471 40);(L 129301 473 299);(L 129302 475 125);(L 129303 478 29);(L 129304 481 750);(L 129305 482 632);(L 129306 484 32);(L 129307 486 186);(L 129308 487 222);(L 129309 493 61);(L 129310 501 150)] (L 0 0 0).
Definition pack n:=let r:=route (Z.of_nat n) in
 ArbBus.Cat (ArbBus.Cat (agwire (hit (s0 r)) 1) (agwire (hit (s1 r)) 1))
            (ArbBus.Cat (agwire (hit (s2 r)) 1) (agwire (hit (s3 r)) 1)).
Definition previous n:=match n with O=>bits4 (route 0) | S m=>op (source m) end.
Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n)
 [308;312;320;324;328;333;338;342;345;348;352;355;356;357;358;359;360;365;378;380;381;383;384;386;388;391;392;395;403;406;411;415;417;418;420;427;431;433;436;440;443;447;451;452;455;456;458;463;465;467;471;473;475;478;481;482;484;486;487;493;501;0]%nat) (seq 0 502).
Definition check f n:=ShiftCheck.drive f (source n) 4 (VExprBinOp VBinBOr (previous n) (bits4 (route (Z.of_nat (S n))))).
Lemma certified:forallb (check (ResultCheck.cache mask)) (seq 0 63)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ok n:(n<64)%nat -> ArbBus.valid (pack n).
Proof.
 intro N. pose proof (ExLoadAgPath.verified (Z.of_nat n) ltac:(lia)) as (_&_&[_ [A _]]&[_ [B _]]&[_ [C _]]&[_ [D _]]).
 unfold pack,agwire. cbn [ArbBus.valid ArbBus.width].
 repeat split;try lia;try assumption.
Qed.
Lemma merged d st l a b x y :
 observed d st -> drives l 4 (VExprBinOp VBinBOr a b) ->
 Select.good d st 4 a x -> Select.good d st 4 b y ->
 Select.good d st 4 (op l) (Z.lor x y mod 2^4).
Proof.
 intros H T [X P] [Y Q]. assert (B:0<=Z.lor x y mod 2^4<2^4) by (apply Z.mod_pos_bound;lia).
 split;[exact B|]. apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact B|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
 change (Sret (HMapBits (szBOr (Build_SZ x 4 false) (Build_SZ y 4 false))) = value 4 (Z.lor x y mod 2^4)).
 unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id, !Z.mod_mod by lia. rewrite <- (Z.land_ones (Z.lor x y) 4),Z.land_lor_distr_l,!Z.land_ones by lia. reflexivity.
Qed.

End PipelineAgMask.
