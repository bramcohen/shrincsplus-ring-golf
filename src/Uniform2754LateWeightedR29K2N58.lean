import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,58,29⟩
def factors := Factors.ofNum 4285 5267 4462

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34ad634f999b47000000000000000000000000000000000000d54ad634f999b47000000000000000000000000000000000000d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨58,65538,0xd57a22f338bbf1700d54c3c1af21474800d5f8ab36914ad9b00d5bb848f0c46d5800d750445b319a1a400d7260a5ab628cda00d7be682c7ced28f00d780623fd1c201d00d92105d9423541a00d7cba22b7c2f50000d91ea13162cd9fd00d1e7ce3e515af68⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨48,65538,0xd77a6534690296e00d77cff1ed20c0f100d77eb47989866f700d73dfdc685286d000d74b9472a7079a700d753528c4539eb800d1f5260b152938100d5005cd98327df100d547810c364751f00db7ec2af46465c000d75fbabd42793e800db9f42c88feba2c00d77b084ff6861cb00dbb04c7780b3e4200d77fde70fc7a08000db9f868ed6b3cca00d7583c514babb4e00db3eb6614a6052d00d5730b1081c35f100d70173d83564d2300cd84fe30a3da70b00d77678b00b7c94200d779129a74860c600d77ac7f52c006ca00d73a36e7094a76b00d747cd932b29a4300d74f8bacc95bf5300d1ddaed024ef61400d3f4fe158e32d2d00d541a33d7a38dc500d90fbcfe2bc024c00d75c5177430c6da00d9273935f23359c00d7774b2a3b16c0d00d933d6f49a4520100d77bf1ec9ef405300d928abe4d4cc9b600d7547571cfcdbe900d7c6bb6776136e100d56d2d41c5b4e9500d35bac15f4da42900cd6e9eb9b8bf1c1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨54,69253,0xd5ff64c68b7053200d70221ebc1ae8370000000000000000000d5413d0e9fbecb200d552847ebf4bae30000000000000000000cfd4cc4e17cc38b00d18c2b9001f002800db92f0bd0460d3a00d76098879691d2100db73668088c7ea300d73fecc471acf2800db3e08cd81eed7800d703cd84990e97000d9e23ca5624fbeb00d55dbb31c66725f00d910df10afb4add00d30661cb266068600d3118d3fa1be9ff00c9f75846c35b9fd0000000000000000000d5f231fc1cb91b100d5f7056fb83d6130000000000000000000d5355ef5d564ee700d5467fa414376490000000000000000000cf8bbafcfe5d85500d165d45266b877000d920e7cd09786db00d75945f6a4386fc00d90b1bfbc7fd30100d738d5f51b2719900d7cad0d0c07b1ce00d5fa54b7abe05cc00d75d5631cb9d19d00d5519dbf09f11fb00d58c1ca4b9258ae00d1e5513e05718cc00cf833cd1707601300c952899f3640b9a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨51,76846,0xd3f992b59f0a892000000000000000000000000000000000000d313d352b435c0f000000000000000000000000000000000000cdc0dd6fa81098800db0927567546c9a00d5bfa2a45f4016900d9b6ea37804feb900d56a913b95b714500d94b7d29720e4ec00d3fe91b10ca6d2900d7b344119a9942d00d322330f1c3269900d59c4d9401c050300cf51c9757efaf6c00cf6f85e748c383d00c725cef8a6258f0000000000000000000000000000000000000d3dd3842c9ac885000000000000000000000000000000000000d1f96f451f5cfb0000000000000000000000000000000000000cd5557670ae03a600d77edd3c0b649bc00d5ae27841238b1300d73e28fffe87acc00d55a6bfbace050f00d5e22a30cfd7b1100d3e21a51e61238000d53e23c36e9c1f800d30abc2dd6c8f3b00d32e65cab41612400cf178ff3a8461f800cd075c3957dd30200c5728fb557d88a7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨181,82502,0xd578c5dddd3691900d38f16d9383bb3900d5240eb3749d7c700d32874e14907a5a00d3973a63a827e4900d171f227cf6135c00d1e6fa31d3b514a00cf60f86ddb7a98000cf950f911fed4ef00cb137fc66485d1000c93106cba7a34ef00c167c33ca966890⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,86942,0xcdd654384f22f2b00cde36b7f59830d700cdec04854a86a6900cb4ece8f4fe81e800cb80b816064c27a00cb9d288bd0b212f00c38e0128963956d00c5fcb32a2e986cc00c753a1f45d1e1fe00d583aad7e3d758100d1377f9604937f500d5176437ab7114100cfb2b696a0ec20600d362275339c322300cdf1e01023589f100d17294aa5610b1000cbaf34770f72fde00cdf046bec5768b100c787d38c4a5710d00c5fc05bb3c2ea1200bd9274c0fb81d6c00cdd778b8808ea3800cde48fff8aeebe400cded29057bf257500cb4ff351c8c4bce00cb81dcd87f28c5f00cb9e4d4e498eb1400c3960475995adde00c5ff67b0501c41e00c754fc376de00a800d3f5f21280d058300d13824836d52bbd00d36bcab6a5087c200cfb3a0739d32ce000d1cf47bbf4a8b1900cdf3049054c44fe00cfe9055f301fd7b00cbb05939884f9c300cd4d0fd5dcb450000c7892dcf5b18fb700c54258b8a58cd9900bd978b6df4de1ca⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨407,90057,0xcb2fe873822787300cb37d7dba387fe30000000000000000000c7b9d6ee1c4d37f00c7f5f9f500870e50000000000000000000c14fcd57a6aefe800c3559e8fa9181ab00d30e36fb23c120d00cdac2a97a8c133000d178158c247102e00cd20226ceae5df200cfcc13880c09ac800cb3d5be7815677100cdd81ac535a8fa500c90efbaf02c956600cb4a0a5b3f741a300c3e5ca02df839ca00c33826ef8324d1300b9f7819b685bd500000000000000000000cb31400a073c73600cb3932d3f5469a70000000000000000000c7bbf2c0ba339c100c7f82d401d0ba230000000000000000000c14dcf33978df0500c3571488929fb6f00d15ebd390af802600cdadf77999e9bd000cfeaf780ef91cd800cd2159b07ff387200cf2d82b1d77c4f300cb3eb92db01b4e600cd378585ed0e1ed00c9101cc6f44600800c9b7dbee4ca403500c3e78141cc40ddd00c1a175316a663b000b9cdac75aff8871⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91551,0xc7879a7f357fd3f000000000000000000000000000000000000c52bcd492acf345000000000000000000000000000000000000bf1d100cc80846900cf612ac385f9de600cb15eec88f1bfc300cde3fe6f96b068d00c97063854d661e000cd23c255f85f7e900c78f8b32035f44800cb27e85120cf4db00c54ca0de18709ed00c796d5550b478fc00c1005ba1d92f3b100bf771b1e51921aa00b70afdfda04af89000000000000000000000000000000000000c789d5df4501869000000000000000000000000000000000000c52d3c91845a247000000000000000000000000000000000000bf1913dd3a906b300cdcaf22a60f7b2600cb17a07bdcbc10300cd3c4401fd362a300c97294250ea971700cb7eb4a7335336000c791cd53c7f0a1f00c9869a95e3e82c900c54e264e8c82bb800c70edfebed0ec0900bfff50bad8d3c9d00bdec504c09dc0c800b5e36363784fde8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨539,92486,0xcdff25a8bdad84800c766e2ee9f7659200cd5a5053530808200c5d58d6a3c0622800cb9a6e7c4fb156500c3f1e83dbeba1eb00c9933c1f7a3bab900c185c10b8599f0d00c700d3750c74a7a00bbd9924280c9de900bdc8cc80d55389b00b1e54c7e12eac88⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,93746,0xc10e984249d4c2300c117677cc96b40200c11d30a83303e5800bd52c4a2750e48e00bd89e1ba942c0fa00bda948e5f21c44600b5bb542629607fc00b7cf21b7ef2ed7800b930dd522fcd40e00c91965a5493591900c3b6a40d39d1e2000c776fa677c0091d00c319616806d71df00c5b0a88e7388fdc00c12121c497ed5ee00c39737d3a09990a00bdbd364450b466b00bfddbe2fa22e84e00b95db953eca520200b7c8a5455600bc200af848ded56a9bed00c10e984249d4c2300c117677cc96b40200c11d30a83303e5800bd52c4a2750e48e00bd89e1ba942c0fa00bda948e5f21c44600b5bb542629607fc00b7cf21b7ef2ed7800b930dd522fcd40e00c91965a5493591900c3b6a40d39d1e2000c776fa677c0091d00c319616806d71df00c5b0a88e7388fdc00c12121c497ed5ee00c39737d3a09990a00bdbd364450b466b00bfddbe2fa22e84e00b95db953eca520200b7c8a5455600bc200af848ded56a9bed⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨409,94643,0xbd3ffbb2e2ed38700bd4999f584f623f0000000000000000000b9a8633dcbdffc500b9e84fd2b6dddb80000000000000000000b34ff676618639200b53b94c81a004a300c54c31a66cb873300c101dea955a332a00c3b6e472aa875fb00bf4839ff3bf885e00c1f85baf6cbd62100bd504d3fe82292300bfe2c4b7b054b9c00bb0972a3994e11100bd370b53a7c76ed00b5b9ef4269923d800b526fb4078ace7100abc95ca6498cbf40000000000000000000bd3ffbb2e2ed38700bd4999f584f623f0000000000000000000b9a8633dcbdffc500b9e84fd2b6dddb80000000000000000000b34ff676618639200b53b94c81a004a300c54c31a66cb873300c101dea955a332a00c3b6e472aa875fb00bf4839ff3bf885e00c1f85baf6cbd62100bd504d3fe82292300bfe2c4b7b054b9c00bb0972a3994e11100bd370b53a7c76ed00b5b9ef4269923d800b526fb4078ace7100abc95ca6498cbf4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94649,0xb9861097ff4e879000000000000000000000000000000000000b71a544999a1ff1000000000000000000000000000000000000b11480b3cf55d1c00c18523e8846c22200bd2e100afbaf14100c1018858a526ab600bb81c1721b9d0cb00bf29ef468a84a1600b98eed47fa366bd00bd2133054bdccf300b73c1245790034300b97c72779b67c1000b1dab3c073ef8f500b159daab801867800a7ed94d2f7855eb000000000000000000000000000000000000b9861097ff4e879000000000000000000000000000000000000b71a544999a1ff1000000000000000000000000000000000000b11480b3cf55d1c00c18523e8846c22200bd2e100afbaf14100c1018858a526ab600bb81c1721b9d0cb00bf29ef468a84a1600b98eed47fa366bd00bd2133054bdccf300b73c1245790034300b97c72779b67c1000b1dab3c073ef8f500b159daab801867800a7ed94d2f7855eb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨583,94480,0xbdcaaad63d9a57c00b9644c1368ec68d00bd2fef75006007400b7c77471e706fc600bb5f277923f25f800b5d4da8d8bfeb9a00b9507c8e063862e00b36491143cbc7f400b5a54129e9d88a600adbbe793040083400ad751c2edb85fe900a3cdd59570bc28e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,100428,0xb323500af323aac00b32ccf6b401721600b3330c46fb7a2d900af57524d3b3fd6800af8e80af9f4024900afadf1b5044a0fb72a7961a3fe4485b200a9b7fa03ca41f9300ab23dd933e08a8300bb8e6a1fcfe8bc500b70f67fbe8d93df00b9ef50f1e0db73c00b544c4dfaeec16100b90a828ab87a05400b3374c34c6d1c2a00b5d5099f08edc4200afc1e553c64e1d300b3046866d907e2b00ab4fdae032e74d200a9d78cc8330100f00a14a55b76acaf2d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,101512,0xaf5bf44be12591b00af66506797c47730000000000000000000abb2a5fb074cf1400abf2fb8c55dd6660000000000000000000a548c0d30e491b700a72d293c0f62f2f00b7dd54686be96ff00b3412b0099eb43000b7261c730e5b7c700b17d6e8b9d2dae000b53baf3aae9e87e00af6d87fcc5eece300b31af4a4b526f4e00ad0eea20e9fa18900af56e997f58da6900a7a7ba6d3581c9800a7386213fa288ef009da2b320e263648⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,101695,0xabad8679de9e77b000000000000000000000000000000000000a92367aa6ec3594000000000000000000000000000000000000a30fdcf77b4c36e00b51e463a08179ce00af7e2c19acc519100b360d38fd2851a400adc6af0ff5e761800b17ca5f25714a8a00abb71f64c11214100af590b76d67df6600a9458e26fe805b900aba898390a6e25a00a3c92e2a4bdcbf600a372d48ed24e9b10099ca3602fa00c16⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,101894,0xb15ca7c0486443c00abccf9bde97f07700afac9db9267928f00ab116dea448273600adcbff72f2415ce00a905d981b49e2a200ab99d870e30e74200a5733fdfe4fcf9c00a7de57dcdaa7fe0009fb75aeab8dd305009f98e8fd6ebeea40095badb3eaa4e929⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,102958,0xa51ce0ea20daf7c00a52624f7531801e00a52c3adc99cf36700a14a69f9e49cd1500a17ee9347d0cc0800a19cd2b1be006f07299898960a424348009ba4ec583029739009d1676e02fb7ed100adab1197b3bec7300a91619ca11880f900ad03163648e882000a744dacf6ddfd0300ab1059739f12ed500a530603edd7f77200a7d545ceb81544200a1afcddcc70f39800a500ff7dfc6cd59009d401525ab6d946009bd7fbcaff37e4700933f3ad025b0cd4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,103782,0xa156701da45c71800a1608f80ad6775f00000000000000000009da653506e96663009de3d5968df1ebb00000000000000000009742a31fe66181c009922d90501b026e00a9fed17e2cfb10b00a5491787893f66200a93404dcf96b93a00a37e9c5d5a8358500a743ebebb78f70a00a1679cb907578e900a51d1b48e9868b9009f0665119b2e8ec00a1550f65338bc240099973f5f37298e600993b90567470cd4008f983dd93603d0a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103790,0x9da9e8adc0c65a80000000000000000000000000000000000009b1d639bab10873000000000000000000000000000000000000950c271256f280a00a733307d700372a00a1892da4a1b261b00a57325ad28667ba009fcabb5a7e83bbe00a389028d41db4d2009db35339f1d29c000a15e575cf88867d009b3e3634e97f4ee009da9b7b8584edf80095bcb512fc7c77600957997fd368e6a3008bc3860b48615f1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103881,0xa377fd86cbe2f13009ddd1b46343cff100a1c597b6107f583009d15d1bef2f748c009fde504557e7b12009b05b8b26d83fdc009da38d7c774cf6900976e7fe6ef9ba2a0099e45f33a4e0ac50091b333cbc86fd420091a3b30e6b97d2b008798a26bf88a3cd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104549,0x97221956174435500972af7226632ddf009730e1e22d0f5680093549174918769b0093868deee67503c0093a2d00bec82efd008b8c5d39bfd1684008dc0ed9b0f0efd4008f1f4734f5e85b4009fc8392a6a8db5c009b20b57d5690bbf009f10b71dd0d59ec00994c6896ad60db7009d1b38878c23451009734ccff70d14aa0099e3806f2b78e440093b49255ca0dfdd00970956b969e902c008f471e211501744008dbc51650fa241000852b85970e1e428⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104807,0x9360873fa7ccb2100936a72f2191804000000000000000000008fb9fa0f4f804ee008ff6032405b2f6d00000000000000000008947aa9425e55da008b3b20d54f0c9b8009d0ddcee37c6b940097553227468d9bb009b428b99ef47f2500958962b42d3a14800995152cdb0d524a009371415b2fac72c009728380a126878e00910eabb2cca7197009364f27ec11b191008bacc74eded106d008b2f058a9b8a26b00818751c4261bc7a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104232,0x8fab7bf8e78ea590000000000000000000000000000000000008d1e25bf9aaecbf00000000000000000000000000000000000085c5e72d97a0deb009939c106ad9e12500938cf9a0a0712a800977912d32d07dea0091cce63ede88c6800958df12327c4012008fb4b187f8bff5c009361ce72d9d964b008d3ea20338cb2f9008fabd691cc45c410087b073f8eb71c180085fc7b1a214ef6c00795847ce8c3bd44⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104072,0x9564edaa2218110008fc35ef149c3a090093acab722827882008f05875137b89d10091c0fc20f6fe148008be7e36f52d0ab9008f8446639d8549600894b24efc31cb4c008ba89a4d7616113008318aaa742bff1a007de6b71294aabe90071aefa0ca9c2b68⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105304,0x87caffc1fcb90a30087e18e8d69896650087ee5442851fd460083b200ee466a1760085116a1d073b9e400852d3001ea365e1007969c6fc8a0c6e1007dabd4f8dd081dd007f2427959c655a800918e343576c8e96008bf50f699ca592a008fd5b97b24bcd43008b1bb477bc58ed6008dd9ceebbd24f5c0087f7082c1365077008b7c72a08d9414e00853ebbb22ffbd5300875b1cbc9b85245007f5268a8af6563600758e5b536efcd7700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107227,0x83d233eebb29d4b0083e6beb3dc2bd5100000000000000000007fbab9236b6e192008115640ac4fee34000000000000000000075108188c721e5b0079b92abac4e451b008da48ebd8bea7ce0089069450a92d203008be66dd7c180581008722f62e74150490089df6379ce1961d0083f46251db4849c00877c935381f8e79008137f3cb6c20ec40083756af0092b3b5007b5d439f45003a90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108479,0x7fdc87c0dfbc8350000000000000000000000000000000000007beae2df6a432ca0000000000000000000000000000000000007118ffea2b9965d0089ab4374be5654c008509730b341ce140087e8957fc0013b1008322b5fa9b4f3910085dc0b5d7d29f36007fecfbce9b35674008377691212f9b6b007d29b90d93a26c8007f735f53c38c0d5007707b3d446cf5dd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109444,0x85a790c369ced4d00810627d5653676c0083df32ec07649cb007f1b7f88891a02f0081ca51ff6a058fe007bd33d288463c8e007f5ac5fd5abf5840077f5bd5e24a5327007b2e4039666bc9b006d4fedbc0e2c7850000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 200276069438263188858099953906337630388358785128168298959027386

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
